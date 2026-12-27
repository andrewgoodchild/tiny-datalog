#!/usr/bin/env python3
"""Run the test suite, which lives in tests/.

    python3 tests.py                         # everything, one at a time
    python3 tests.py -j 4                    # everything, 4 at a time
    python3 tests.py FoilTests SLGTests      # some classes
    python3 tests.py LintTests.test_name     # one test

Classes go by name alone, whichever file they are in.  Other options
are unittest's (`-f`, `-k`, ...).  Two sets of slow tests are skipped
unless TINY_DATALOG_LESSONS=1 is set, as CI does: the lessons' quoted
output, and mutation testing of the two biggest programs."""

import argparse
import glob
import importlib
import os
import re
import subprocess
import sys
import unittest
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))

# `tests` is the package, not this file: Python prefers a directory
for path in sorted(glob.glob(os.path.join(HERE, "tests", "test_*.py"))):
    module = importlib.import_module("tests." + os.path.basename(path)[:-3])
    for name, thing in vars(module).items():
        if isinstance(thing, type) and issubclass(thing, unittest.TestCase):
            # two classes of one name, and one's tests would never run
            if globals().setdefault(name, thing) is not thing:
                sys.exit("two test classes are called %s: %s and %s" % (
                    name, globals()[name].__module__, thing.__module__))
del name, thing     # or the last class would be found twice


def run_parallel(jobs, options, names):
    """The same tests in `jobs` processes.  They are dealt out like
    cards, into more hands than there are jobs, so that no process is
    left with all the slow ones; only a hand that fails is printed."""
    loader, here = unittest.TestLoader(), sys.modules[__name__]
    suite = (loader.loadTestsFromNames(names, here) if names
             else loader.loadTestsFromModule(here))

    def flat(tests):
        for t in tests:
            if isinstance(t, unittest.TestSuite):
                yield from flat(t)
            else:
                yield t

    # a name that does not exist loads as a stand-in that fails
    ids = ["%s.%s" % (type(t).__name__, t._testMethodName) for t in flat(suite)
           if type(t).__module__ != "unittest.loader"]
    ids += [n for n in names if not hasattr(here, n.split(".")[0])]
    hands = min(len(ids), 8 * jobs)

    def play(i):
        return subprocess.run(
            [sys.executable, os.path.join(HERE, "tests.py")] + options
            + ids[i::hands], capture_output=True, text=True, cwd=HERE)

    ran = skipped = failed = 0
    with ThreadPoolExecutor(jobs) as pool:
        for r in pool.map(play, range(hands)):
            ran += sum(map(int, re.findall(r"^Ran (\d+) test", r.stderr, re.M)))
            skipped += sum(map(int, re.findall(r"skipped=(\d+)", r.stderr)))
            if r.returncode:
                failed += 1
                print(r.stdout + r.stderr, file=sys.stderr)
    print("ran %d of %d tests, %d skipped: %s" % (
        ran, len(ids), skipped,
        "%d batches FAILED" % failed if failed else "OK"))
    return 1 if failed or ran != len(ids) else 0


if __name__ == "__main__":
    ap = argparse.ArgumentParser(add_help=False, allow_abbrev=False)
    ap.add_argument("-j", "--jobs", type=int, default=1)
    args, rest = ap.parse_known_args()
    if args.jobs > 1:
        sys.exit(run_parallel(args.jobs,
                              [a for a in rest if a.startswith("-")],
                              [a for a in rest if not a.startswith("-")]))
    unittest.main(argv=sys.argv[:1] + rest, verbosity=2)
