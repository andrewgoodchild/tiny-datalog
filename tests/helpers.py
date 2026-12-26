"""What the test modules share: the repository's paths and programs,
and running a command line."""

import os
import subprocess
import sys
import tempfile

from tiny_datalog.core import parse

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def query_atom(q):
    return parse(q + ".")[0].head


def load(name):
    with open(os.path.join(HERE, "programs", name)) as fh:
        return fh.read()


def chain(n):
    """edge facts for a chain n1 -> n2 -> ... -> n<n>."""
    return "".join("edge(n%d, n%d)." % (i, i + 1) for i in range(1, n))


def run_cli(script, *args):
    return subprocess.run(
        [sys.executable, os.path.join(HERE, script)] + list(args),
        capture_output=True, text=True, cwd=HERE)


def program_file(text, suffix=".dl"):
    fh = tempfile.NamedTemporaryFile("w", suffix=suffix, delete=False)
    fh.write(text)
    fh.close()
    return fh.name


def _run_datalog_cli(case, text, *args, tool="datalog"):
    """Run datalog.main (or another module's, as tool=) on a program
    text; (exit code, stdout, stderr)."""
    import contextlib, importlib, io
    main = importlib.import_module("tiny_datalog." + tool).main
    fh = tempfile.NamedTemporaryFile("w", suffix=".dl", delete=False)
    fh.write(text)
    fh.close()
    case.addCleanup(os.unlink, fh.name)
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        code = main(list(args) + [fh.name])
    return code, out.getvalue(), err.getvalue()
