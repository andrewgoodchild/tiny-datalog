"""The course held to its word: lessons, exercises, programs, README."""

import os
import re
import subprocess
import sys
import unittest

from tiny_datalog import (
    chase, containment, diagnose, foil, mutation, prolog, subsumption,
    synthesis)
from tiny_datalog.datalog import (
    _sort_key, DatalogError, format_fact, match_answers, parse, Program,
    run_program)
from tiny_datalog.incremental import IncrementalEngine
from tiny_datalog.magic import magic_query
from tiny_datalog.semantics import stable_models, well_founded
from tiny_datalog.semiring import run_semiring
from tiny_datalog.slg import SLGEngine
from tiny_datalog.tabling import TabledEngine
from tests.helpers import HERE, load, query_atom, run_cli


class GoldenFileTests(unittest.TestCase):
    """cases/<name>/{program.dl, queries, expected} — add a test without
    writing Python (see cases/README.md)."""

    def test_golden_cases(self):
        case_root = os.path.join(HERE, "cases")
        names = sorted(d for d in os.listdir(case_root)
                       if os.path.isdir(os.path.join(case_root, d)))
        self.assertTrue(names, "no golden cases found")
        for name in names:
            with self.subTest(case=name):
                base = os.path.join(case_root, name)
                with open(os.path.join(base, "program.dl")) as fh:
                    engine = run_program(fh.read())
                lines = []
                with open(os.path.join(base, "queries")) as fh:
                    for q in fh:
                        q = q.strip()
                        if not q or q.startswith("%"):
                            continue
                        atom = query_atom(q.rstrip("."))
                        for tup in sorted(
                                match_answers(atom,
                                              engine.rels.get(atom.pred, ())),
                                key=_sort_key):
                            lines.append(format_fact(atom.pred, tup))
                with open(os.path.join(base, "expected")) as fh:
                    expected = [l for l in fh.read().splitlines() if l]
                self.assertEqual(lines, expected)


@unittest.skipUnless(os.environ.get("TINY_DATALOG_LESSONS"),
                     "set TINY_DATALOG_LESSONS=1 to run")
class LessonOutputTests(unittest.TestCase):
    """Every `$ python3 ...` command quoted in a lesson or the README is
    run, and every non-elided quoted output line must appear in the live
    output (whitespace-normalised; trailing timings and comments
    stripped).  Gated behind TINY_DATALOG_LESSONS=1 because it runs ~140
    commands; CI always runs it."""

    SKIP = ("--naive --trace programs/supply-chain.dl",)

    # `sqlite3 FILE SQL`, as far as the lessons use it
    SQLITE = ("import sqlite3, sys\n"
              "db = sqlite3.connect(sys.argv[1], isolation_level=None)\n"
              "for row in db.execute(sys.argv[2]): print(*row, sep='|')")

    def test_lessons_00_to_09(self):
        self.check("lessons/0*.md", 20)

    def test_lessons_10_to_19(self):
        self.check("lessons/1*.md", 40)

    def test_lessons_20_to_29(self):
        self.check("lessons/2*.md", 20)

    def test_lessons_30_and_up(self):
        self.check("lessons/3*.md", 6)

    def test_readme_and_getting_started(self):
        self.check("README.md", 1)
        self.check("lessons/getting-started.md", 1)

    def check(self, pattern, at_least):
        import glob as _glob, shlex as _shlex
        files = sorted(_glob.glob(os.path.join(HERE, pattern)))
        ncmd = 0
        for f in files:
            with open(f) as fh:
                lines = fh.read().split("\n")
            in_fence, lang, buf, blocks = False, "", [], []
            for l in lines:
                if l.startswith("```"):
                    if in_fence:
                        blocks.append((lang, buf))
                        buf = []
                    in_fence = not in_fence
                    lang = l[3:].strip()
                elif in_fence:
                    buf.append(l)
            for lang, b in blocks:
                if lang in ("prolog", "python", "sql"):
                    continue
                i = 0
                while i < len(b):
                    l = b[i]
                    if l.startswith("$ rm -f /tmp/") or (
                            l.startswith("$ ") and "/tmp/" in l
                            and ">" in l):
                        subprocess.run(l[2:], shell=True,
                                       capture_output=True, cwd=HERE)
                        i += 1
                        continue
                    sqlite = l.startswith("$ sqlite3 /tmp/")
                    if sqlite or (l.startswith("$ python3 ")
                                  and not any(c in l for c in "|>;")
                                  and not any(s in l for s in self.SKIP)):
                        try:
                            cmd = _shlex.split(l.split("   #")[0][2:])
                        except ValueError:
                            i += 1
                            continue
                        quoted, j = [], i + 1
                        while j < len(b) and not b[j].startswith("$"):
                            quoted.append(b[j])
                            j += 1
                        ncmd += 1
                        if sqlite:      # the command may not be installed
                            cmd[:1] = ["python3", "-c", self.SQLITE]
                        r = subprocess.run([sys.executable] + cmd[1:],
                                           capture_output=True, text=True,
                                           cwd=HERE)
                        live = " ".join((r.stdout + r.stderr).split())
                        for q in quoted:
                            qs = " ".join(q.split())
                            qs = re.sub(r"\s+in \d+\.\d+s$", "", qs)
                            qs = re.sub(r"\s*\d+\.\d+s\)$", "", qs)
                            qs = re.sub(r"\s+#.*$", "", qs)
                            if (not qs or "..." in qs
                                    or qs.startswith(("#", "%"))):
                                continue
                            self.assertIn(
                                qs, live,
                                "quoted output drifted in %s\n  cmd: %s"
                                % (os.path.basename(f), l))
                        i = j
                    else:
                        i += 1
        self.assertGreaterEqual(ncmd, at_least)


class RepositoryClaimTests(unittest.TestCase):
    """Claims the README makes about the repository itself, so they
    cannot rot silently."""

    def test_no_lesson_paragraph_is_duplicated(self):
        # a bad merge once pasted fifty lines twice; prose structure is
        # outside the transcript checker's reach, so guard it here
        import glob as _glob
        from collections import Counter
        for f in sorted(_glob.glob(os.path.join(HERE, "lessons", "*.md"))):
            with open(f) as fh:
                paras = [p.strip() for p in fh.read().split("\n\n")]
            dups = [p[:60] for p, n in Counter(
                p for p in paras if len(p) > 200).items() if n > 1]
            self.assertEqual(dups, [], "duplicated paragraph(s) in %s"
                             % os.path.basename(f))

    # the three pluggable engines beyond the base one, their registry,
    # and the extensions; core.py and datalog.py are the two larger
    # files the README sizes separately
    SATELLITES = ["engines.py", "magic.py", "tabling.py", "lattice.py",
                  "tablespace.py", "slg.py",
                  "semantics.py", "semiring.py", "defeasible.py",
                  "incremental.py", "prolog.py",
                  "subsumption.py", "containment.py", "chase.py",
                  "diagnose.py", "mutation.py", "foil.py", "synthesis.py",
                  "sat.py", "genericjoin.py",
                  "database/plan.py", "database/evaluate.py",
                  "database/indexes.py", "database/work.py",
                  "database/view.py", "database/store.py",
                  "database/sources.py", "database/why.py",
                  "database/cli.py", "database/questions.py",
                  "database/repair.py"]

    # slg.py is allowed more: SLG is tabling plus a scheduler, local
    # completion and tabled aggregation (lesson 15)
    LIMITS = {"slg.py": 700}

    def test_no_satellite_module_exceeds_its_line_limit(self):
        # measured on the real module, not the root launcher shim
        for name in self.SATELLITES:
            with self.subTest(module=name):
                with open(os.path.join(HERE, "tiny_datalog", name)) as fh:
                    self.assertLessEqual(len(fh.read().splitlines()),
                                         self.LIMITS.get(name, 500))

    def test_mutation_tool_makes_one_line_edits(self):
        # benchmarks/mutate.py runs for hours, so this checks only the
        # edits it makes: each kind, line numbers kept, docstrings spared
        sys.path.insert(0, os.path.join(HERE, "benchmarks"))
        try:
            import mutate
        finally:
            sys.path.pop(0)
        src = ('def f(a, b):\n    """a < b"""\n'
               '    if a < b and not a:\n        return a + 1\n    return b\n')
        found = mutate.mutants(src)
        self.assertEqual({m[5] for m in found},
                         {"compare", "boolop", "drop-not", "arith", "const",
                          "negate-cond", "delete-stmt"})
        self.assertNotIn(2, {m[0] for m in found})       # the docstring
        for m in found:
            out = mutate.apply(src, m)
            self.assertEqual(len(out.splitlines()), len(src.splitlines()))
            self.assertNotEqual(out, src)
        self.assertIn("    if a <= b and not a:\n",
                      [mutate.apply(src, m).splitlines(True)[2]
                       for m in found])

    def test_quoted_test_count_is_current(self):
        # "127 tests" sat in three files while the suite grew past it;
        # a claim about the repository belongs in the repository's tests
        import re as _re
        actual = unittest.TestLoader().discover(
            os.path.join(HERE, "tests"), top_level_dir=HERE).countTestCases()
        sources = [os.path.join(HERE, "README.md"),
                   os.path.join(HERE, "lessons", "getting-started.md")]
        found = 0
        for path in sources:
            with open(path) as fh:
                # the negative lookbehind keeps "python3 tests.py" from
                # reading as a claim of "3 tests"
                for claimed in _re.findall(
                        r"(?<![A-Za-z])(\d+) tests", fh.read()):
                    found += 1
                    self.assertEqual(
                        int(claimed), actual,
                        "%s claims %s tests; the suite has %d"
                        % (os.path.basename(path), claimed, actual))
        self.assertGreater(found, 0, "no test-count claim found to check")

    def test_incremental_reports_its_own_timing(self):
        # the README quotes a repair time; the tool must actually print
        # one, or the claim is unverifiable from the shell
        r = subprocess.run(
            [sys.executable, os.path.join(HERE, "incremental.py"),
             "programs/supply-chain.dl",
             "-u", "vulnerable(pkg100, cve_2026_0002)."],
            capture_output=True, text=True, cwd=HERE)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("'inserted': 1, 'derived': 12", r.stdout)
        self.assertRegex(r.stdout, r"in \d+\.\d+s")
        self.assertIn("from-scratch rebuild", r.stdout)

    def test_readme_links_work_on_pypi(self):
        # the README is also the PyPI project page, where a relative
        # link has no repository to resolve against; and an absolute
        # link into this repo must still name a file that exists
        with open(os.path.join(HERE, "README.md")) as fh:
            targets = re.findall(r"\]\(([^)]+)\)", fh.read())
        repo = "https://github.com/andrewgoodchild/tiny-datalog/blob/main/"
        for target in targets:
            with self.subTest(link=target):
                self.assertRegex(target, r"^(https?://|#)",
                                 "relative link breaks on PyPI")
                if target.startswith(repo):
                    path = target[len(repo):].split("#")[0]
                    self.assertTrue(os.path.exists(os.path.join(HERE, path)),
                                    "links to a missing file")


class ExerciseTests(unittest.TestCase):
    """Every runnable exercise answer, executed — so exercises/ cannot
    rot.  Numbers asserted here are the numbers quoted in the answer
    files."""

    @staticmethod
    def ex(name):
        with open(os.path.join(HERE, "exercises", name)) as fh:
            return fh.read()

    def test_lesson16_views_rewriting(self):
        q = "q(X, Z) :- follows(X, Y), follows(Y, Z)."
        exp_r2 = "q(X, Z) :- follows(X, Y), follows(Y, Z), follows(Z, W)."
        exp_r1 = ("q(X, Z) :- follows(X, Y), follows(Y, X), "
                  "follows(Y, Z), follows(Z, Y).")
        rule = lambda s: parse(s)[0]
        self.assertTrue(containment.contains(rule(q), rule(exp_r2)))
        self.assertTrue(containment.contains(rule(q), rule(exp_r1)))
        self.assertTrue(containment.contains(rule(exp_r2), rule(exp_r1)))
        # maximal is not complete: q answers, the views see nothing
        e = run_program("""
            follows(a, b). follows(b, c).
            v_fof(X, Z) :- follows(X, Y), follows(Y, Z), follows(Z, W).
            v_mut(X, Y) :- follows(X, Y), follows(Y, X).
            q(X, Z) :- follows(X, Y), follows(Y, Z).
        """)
        self.assertEqual(e.rels["q"], {("a", "c")})
        self.assertNotIn("v_fof", e.rels)
        self.assertNotIn("v_mut", e.rels)

    def test_lesson12_menu_field_guide(self):
        menu = """
            isa(dish, item). isa(drink, item).
            define(garnished, and(dish, some(topped_with, herb))).
            define(smoothie, and(drink, some(made_from, fruit))).
            define(house_special,
                   and(dish, some(topped_with,
                                  and(herb, some(grown_in, garden))))).
            role(topped_with). role(made_from). role(grown_in).
        """
        ont = subsumption.load(menu + "\ndisjoint(dish, drink).\n"
                               "define(confused, and(dish, drink)).")
        self.assertEqual(ont.unsatisfiable(), {"confused"})
        supers = ont.classify()
        self.assertIn("garnished", supers["house_special"])
        self.assertNotIn("smoothie", supers["house_special"])
        self.assertIn("dish", supers["garnished"])

    def test_lesson15_latest_departure_by_max(self):
        text = self.ex("15-latest.dl")
        expected = {("brussels", 10), ("london", 9), ("lyon", 17),
                    ("paris", 15), ("rome", 20)}
        self.assertEqual(TabledEngine(parse(text)).query(
            query_atom("leave(X, T)")), expected)
        self.assertEqual(SLGEngine(parse(text)).query(
            query_atom("leave(X, T)")), (expected, set()))
        with self.assertRaisesRegex(DatalogError, "monotone"):
            TabledEngine(parse(text.replace("Arr <= T", "Arr >= T")))

    def test_lesson15_undefined_with_two_conditions(self):
        text = self.ex("15-answers.dl")
        engine = SLGEngine(parse(text))
        self.assertEqual(engine.query(query_atom("win(a)")),
                         (set(), {("a",)}))
        self.assertEqual(engine.tables[("win", ("a",))][("a",)],
                         {frozenset({("-", ("win", ("b",)))}),
                          frozenset({("-", ("win", ("c",)))})})
        self.assertEqual(well_founded(parse(text))[1],
                         {("win", ("a",)), ("win", ("b",)), ("win", ("c",))})
        # exercise 2's counters
        engine = SLGEngine(parse(load("left-recursive.dl")))
        engine.query(query_atom("ancestor(abe, X)"))
        self.assertEqual((engine.stats["answers returned"],
                          engine.stats["clause resolutions"],
                          engine.stats["steps"]), (8, 6, 10))

    def test_lesson13_bounded_arithmetic_answers(self):
        engine = run_program(self.ex("14-answers.dl"))
        self.assertIn(("n2", "n3", "n6"), engine.rels["times"])
        # sixteen overflows into absence
        self.assertFalse({x for x in engine.rels["times"]
                          if x[:2] == ("n4", "n4")})
        # division is multiplication queried backwards
        self.assertEqual({x for x in engine.rels["times"]
                          if x[0] == "n3" and x[2] == "n6"},
                         {("n3", "n2", "n6")})
        self.assertEqual(len(engine.rels["lt"]), 45)

    def test_lesson1_cousins_and_aunts(self):
        engine = run_program(self.ex("01-answers.dl"))
        self.assertIn(("carl", "dana"), engine.rels["cousin"])   # real cousins
        self.assertIn(("carl", "carl"), engine.rels["cousin"])   # the documented bug
        self.assertIn(("ann", "carl"), engine.rels["aunt_or_uncle"])
        self.assertIn(("bob", "carl"), engine.rels["aunt_or_uncle"])  # ditto

    def test_lesson2_component_and_bom(self):
        engine = run_program(self.ex("02-answers.dl"))
        self.assertIn(("a", "c"), engine.rels["same_component"])
        self.assertNotIn(("a", "d"), engine.rels["same_component"])
        self.assertEqual(len(engine.rels["has_part"]), 15)
        rounds_with_parts = [r for r in engine.stats[0]["iterations"]
                             if "has_part" in r]
        self.assertEqual(len(rounds_with_parts), 5)

    def test_lesson2_chain16_round_counts(self):
        edges = "".join("edge(n%d, n%d)." % (i, i + 1) for i in range(1, 16))
        base = "path(X, Y) :- edge(X, Y)."
        linear = run_program(edges + base
                             + "path(X, Z) :- edge(X, Y), path(Y, Z).")
        nonlin = run_program(edges + base
                             + "path(X, Z) :- path(X, Y), path(Y, Z).")
        self.assertEqual(len(linear.stats[0]["iterations"]), 16)
        self.assertEqual(len(nonlin.stats[0]["iterations"]), 6)

    def test_lesson3_childless_and_cycles(self):
        engine = run_program(self.ex("03-answers.dl"))
        self.assertEqual(engine.rels["has_no_children"],
                         {("carl",), ("dana",)})
        self.assertEqual(engine.rels["off_cycle"], {("d",)})
        self.assertEqual(max(engine.program.strata.values()), 2)

    def test_lesson4_magic_counts(self):
        clauses = parse(load("family.dl"))
        full = run_program(load("family.dl"))
        full_total = sum(len(full.rels[p]) for p in full.program.idb)
        m, _a = magic_query(clauses, query_atom("ancestor(abe, X)"))
        m_total = sum(len(m.rels.get(p, ())) for p in m.program.idb)
        self.assertEqual((m_total, full_total), (11, 14))

    def test_lesson5_win_chain_unique_model(self):
        models = stable_models(parse(
            "move(a,b). move(b,c). move(c,d). "
            "win(X) :- move(X, Y), not win(Y)."))
        self.assertEqual(len(models), 1)
        self.assertEqual({a for a in models[0] if a[0] == "win"},
                         {("win", ("a",)), ("win", ("c",))})

    def test_lesson6_modified_routes(self):
        text = self.ex("08-answers.dl")
        self.assertEqual(
            run_semiring(text, "minplus").value("path", ("a", "e")), 6)
        self.assertEqual(
            run_semiring(text, "count").value("path", ("a", "e")), 4)
        self.assertEqual(
            len(run_semiring(text, "why").value("path", ("a", "e"))), 4)

    def test_lesson7_exact_probability_script(self):
        r = subprocess.run(
            [sys.executable, os.path.join(HERE, "exercises",
                                          "09-exact-prob.py")],
            capture_output=True, text=True, cwd=HERE)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("0.934450", r.stdout)
        self.assertIn("exact >= Viterbi: True", r.stdout)

    def test_lesson8_diamond_overdelete(self):
        inc = IncrementalEngine(self.ex("10-answers.dl"))
        stats = inc.delete("edge(s, m1).")
        self.assertEqual((stats["over_deleted"], stats["rederived"],
                          stats["net_removed"]), (6, 4, 2))

    def test_lesson9_mult_and_finite_failure(self):
        engine = prolog.load(load("peano.pl"))
        answers, _ = engine.query(
            query_atom("mult(s(s(zero)), s(s(zero)), X)"), max_solutions=1)
        self.assertEqual(str(answers[0]["X"]), "s(s(s(s(zero))))")
        answers, _ = engine.query(
            query_atom("mult(X, s(s(zero)), s(s(s(s(zero)))))"),
            max_solutions=1)
        self.assertEqual(str(answers[0]["X"]), "s(s(zero))")
        answers, incomplete = engine.query(query_atom("lt(X, zero)"))
        self.assertEqual(answers, [])
        self.assertFalse(incomplete)   # finite failure, not a timeout

    def test_lesson10_grandmother_and_dad(self):
        ont = subsumption.load(self.ex("12-answers.dl"))
        self.assertEqual(ont.direct_subsumers()["grandmother"], {"mother"})
        self.assertIn(("dad", "father"), ont.equivalences())

    def test_lesson12_amputations(self):
        for role, found in ("site", True), ("removes", False):
            ont = subsumption.load(load("anatomy.dl") + """
                define(off_head, and(amputation, some(%s, femur_head))).
                define(off_leg, and(amputation, some(%s, leg))).""" % (
                    role, role))
            self.assertEqual("off_leg" in ont.classify()["off_head"], found)
            self.assertIn("fracture_of_femur",
                          ont.classify()["fracture_of_femur_head"])

    def test_lesson12_reflexive_part_of(self):
        text = subsumption.load(load("anatomy.dl") + """
            define(of_the_femur, some(part_of, femur)).""").emit()
        fact = ("femur", "of_the_femur")
        self.assertNotIn(fact, run_program(text).rels["subs"])
        text += ("reflexive(part_of)."
                 "link(C, R, C) :- concept(C), reflexive(R).")
        self.assertIn(fact, run_program(text).rels["subs"])

    def test_lesson11_magic_bob_counts(self):
        m, _a = magic_query(parse(load("family.dl")),
                            query_atom("ancestor(bob, X)"))
        total = sum(len(m.rels.get(p, ())) for p in m.program.idb)
        self.assertEqual(total, 3)   # 2 magic facts + 1 answer fact
        self.assertEqual(m.rels["magic#ancestor#bf"], {("bob",), ("carl",)})

    def test_lesson12_average_parts(self):
        engine = run_program(self.ex("13-answers.dl"))
        self.assertEqual(engine.rels["average_parts"],
                         {("alice", 180, 2), ("bob", 990, 2)})

    def test_lesson13_duality(self):
        te = TabledEngine(parse(load("family.dl")))
        te.query(query_atom("ancestor(bob, X)"))
        table_patterns = {key[1][0] for key in te.tables
                          if key[0] == "ancestor"}
        m, _a = magic_query(parse(load("family.dl")),
                            query_atom("ancestor(bob, X)"))
        magic_starts = {t[0] for t in m.rels["magic#ancestor#bf"]}
        self.assertEqual(table_patterns, magic_starts)


class FieldLessonExerciseTests(unittest.TestCase):
    """The runnable answers of lessons 20-24, and the numbers their
    answer files quote."""

    @staticmethod
    def ex(name):
        with open(os.path.join(HERE, "exercises", name)) as fh:
            return fh.read()

    def test_lesson20_duties_scoping_and_depth(self):
        e = run_program(self.ex("20-answers.dl"))
        self.assertEqual(e.rels["violation"], {("r2",), ("r3",)})
        # the forged block-2 right is invisible to the authorizer
        self.assertFalse(e.rels.get("authorized"))
        self.assertEqual({g for u, g in e.rels["in_group2"] if u == "alice"},
                         {"eng", "staff"})

    def test_lesson20_unscoped_forgery_escalates(self):
        text = "\n".join(l for l in load("token.dl").splitlines()
                         if not l.startswith(("check(", "passes(",
                                              "resource(", "operation(")))
        e = run_program(text + "right(file2, write). resource(file2)."
                        " operation(write).")
        self.assertEqual(e.rels["authorized"], {()})

    def test_lesson21_context_sensitivity_and_reaching_defs(self):
        e = run_program(self.ex("21-answers.dl"))
        self.assertEqual(e.rels["finding"], {("sink1", "t")})
        self.assertEqual({c for c, v in e.rels["tainted_in"] if v == "p"},
                         {"c1"})
        self.assertEqual({d for d, n in e.rels["reaches"] if n == "n4"},
                         {"d1", "d2"})
        self.assertEqual(e.rels["kills"], {("n1", "d2"), ("n3", "d1")})

    def test_lesson21_robot_call_site(self):
        e = run_program(load("callgraph.dl") + "alloc(d, h6)."
                        " heap_type(h6, robot). vcall(s3, d, speak, z).")
        self.assertIn(("s3", "robot_speak"), e.rels["calls"])
        self.assertEqual({h for v, h in e.rels["pt"] if v == "z"}, {"h5"})

    def test_lesson23_interval_constraints_and_withdrawals(self):
        e = run_program(self.ex("23-answers.dl"))
        found = {str(c): [s["P"] for s in f] for c, f in e.violations()}
        self.assertEqual(sorted(found.values()), [["ann"], ["ben"]])
        w = run_program(self.ex("23-withdrawn.dl"))
        self.assertEqual(
            {(c, k) for c, k in ((r["C"], r["K"]) for r in w.query(
                'holds_at(carol, works_at, C, "2021-09-30", K)'))},
            {("initech", "2021-10-01"), ("globex", "2024-01-01")})

    def test_lesson23_programs(self):
        e = run_program(load("employment.dl"))
        self.assertEqual(e.query("colleagues(X, Y, C)"),
                         [{"X": "alice", "Y": "bob", "C": "acme"},
                          {"X": "alice", "Y": "carol", "C": "globex"}])
        b = run_program(load("employment-bitemporal.dl"))
        self.assertEqual(
            [r["C"] for r in b.query(
                'holds_at(bob, works_at, C, "2021-09-30", K)')],
            ["acme", "initech"])

    def test_lesson24_memory_and_answers(self):
        m = run_program(load("memory.dl"))
        [(c, found)] = m.violations()
        self.assertEqual(found, [{"E": "user", "R": "manager",
                                  "O1": "dana", "O2": "sam"}])
        e = run_program(self.ex("24-answers.dl"))
        self.assertEqual(e.query("current(user, manager, M)"),
                         [{"M": "dana"}])
        [(c, found)] = e.violations()
        self.assertEqual(found[0]["D"], "satay")

    def test_lesson24_product_semiring_script(self):
        r = subprocess.run(
            [sys.executable, os.path.join(HERE, "exercises",
                                          "24-product-semiring.py")],
            capture_output=True, text=True, cwd=HERE)
        self.assertEqual(r.returncode, 0, r.stderr)
        product, best = r.stdout.splitlines()
        self.assertIn("0.72", product)
        self.assertIn("manager(user, dana)", product)
        self.assertIn("0.72", best)
        self.assertNotIn("dana", best)

    def test_lesson22_answers(self):
        c = chase.Chase(parse(self.ex("22-answers.dl")))
        c.run()
        self.assertIsNone(c.cycle)                 # weakly acyclic
        self.assertEqual(c.nulls, 2)
        self.assertEqual([t[0] for t in c.rels["works_in"]], ["e"])

    def test_lesson22_sameas_growth(self):
        text = load("kg-sameas.dl") + (
            'triple(acme_eu, vatId, "GB123"). sameAs(s_1187, acme_eu).')
        sizes = lambda e: tuple(len(e.rels[p])
                                for p in ("same", "copy", "ctriple"))
        self.assertEqual(sizes(run_program(text)), (43, 42, 7))
        text += ("triple(zenith, locatedIn, york)."
                 " triple(zenith_ltd, supplies, gears)."
                 " sameAs(zenith, zenith_ltd).")
        self.assertEqual(sizes(run_program(text)), (49, 46, 9))

    def test_lesson22_managers_in_some_department_never_stop(self):
        text = load("org-chart.dl").replace(
            "works_in(M, D) :- manages(M, D).",
            "works_in(M, D2) :- manages(M, D).")
        with self.assertRaises(chase.ChaseBudget):
            chase.Chase(parse(text), max_nulls=50).run()


class FieldLessonProgramTests(unittest.TestCase):
    """The programs of lessons 20-22: what each lesson claims about them."""

    def test_access_check_list_and_type_guard(self):
        e = run_program(load("access.dl"))
        self.assertEqual({u for u, a, o in e.rels["can"]
                          if a == "view" and o == "roadmap"},
                         {"alice", "bob"})
        # without the user/1 guard, groups answer "who?"
        self.assertIn(("staff", "viewer", "roadmap"), e.rels["has"])

    def test_access_fails_open_and_closed(self):
        text = "\n".join(l for l in load("access.dl").splitlines()
                         if not l.startswith(("suspended", "hr_feed")))
        e = run_program(text)
        self.assertIn(("bob", "view", "handbook"), e.rels["allowed_open"])
        self.assertFalse(e.rels.get("allowed"))
        e = run_program(load("access.dl"))
        self.assertNotIn(("bob", "view", "handbook"), e.rels["allowed_open"])

    def test_token_check_vetoes_the_write(self):
        e = run_program(load("token.dl"))
        self.assertEqual(e.rels["allow"], {()})
        self.assertFalse(e.rels.get("authorized"))
        e = run_program(load("token.dl").replace("operation(write)",
                                                 "operation(read)"))
        self.assertEqual(e.rels["authorized"], {()})

    def test_call_graph_is_more_precise_than_cha(self):
        e = run_program(load("callgraph.dl"))
        self.assertEqual(e.rels["calls"],
                         {("s1", "dog_speak"), ("s2", "cat_speak")})
        self.assertEqual(len(e.rels["calls_cha"]), 6)
        self.assertEqual({h for v, h in e.rels["pt"] if v == "x"}, {"h3"})

    def test_taint_finds_the_flow_and_the_false_positive(self):
        e = run_program(load("taint.dl"))
        self.assertEqual(e.rels["finding"],
                         {("sink1", "t"), ("sink2", "k")})

    def test_kg_rdfs_types_and_the_clash(self):
        e = run_program(load("kg.dl"))
        self.assertEqual({c for s, p, c in e.rels["triple"]
                          if s == "dana" and p == "type"},
                         {"employee", "manager", "person"})
        self.assertEqual(e.rels["clash"], {("sales", "person", "team")})
        self.assertIn(("sales", "managedBy", "dana"), e.rels["triple"])

    def test_sameas_materialised_against_rewritten(self):
        e = run_program(load("kg-sameas.dl"))
        self.assertEqual((len(e.rels["same"]), len(e.rels["copy"]),
                          len(e.rels["ctriple"])), (31, 30, 6))


class ProgramExpectationTests(unittest.TestCase):
    """Lesson 27 turned on the course itself.  Every program in
    programs/ states what it should derive, in an expectations file
    next to it, or says here why it cannot; and no one-edit mistake
    that changes an answer of a tested program goes unnoticed."""

    # expectations kept under another name: a sibling's, or a lesson's
    SHARED = {"lending-checked.dl": "lending.expect",
              "ancestor-learned.dl": "ancestor.examples",
              "ancestor-foil.dl": "ancestor-sparse.examples"}
    # drafts with a bug in them, which the expectations must catch
    WRONG = {"access-draft.dl": "access.expect",
             "lending-draft2.dl": "lending.expect",
             "lending-typo.dl": "lending.expect"}
    # refused by the engine, which is what their lesson is about
    REFUSED = {
        "ancestors-forever.dl", "late-unsafe.dl", "lending-draft1.dl",
        "org-chart.dl",                                    # unsafe
        "no-arithmetic.dl", "family-ontology.dl", "anatomy.dl",  # not Datalog
        "barber.dl", "cafe-paradox.dl", "colouring.dl",
        "eligibility-choice.dl", "eligibility-paradox.dl", "vouching.dl",
        "win.dl",                                # negation in a cycle
        "cyclic-agg.dl", "earliest.dl", "earliest-wrong.dl",
        "widest.dl"}                             # aggregation in a cycle
    # shipped violating a constraint, on purpose
    VIOLATING = {"memory.dl", "lending-draft2-checked.dl"}
    EXEMPT = {
        "packages.dl": "its facts are in packages.sql; test_database.py",
        "recall.dl": "its facts are in recall.sql; test_joins.py",
        "kinship.dl": "facts only: the rules are what lessons 25-26 learn",
        "employment-typo.dl": "its one rule can never fire; lint says so",
        "queens.dl": "minutes bottom-up; lesson 15 runs it goal-directed"}
    # lesson 27 teaches from these survivors, so they are left alive
    GAPS = {"access.dl"}
    SLOW = {"from-start.dl", "supply-chain.dl"}

    @classmethod
    def setUpClass(cls):
        folder = os.path.join(HERE, "programs")
        cls.files = sorted(os.listdir(folder))
        cls.programs = [f for f in cls.files if f.endswith(".dl")]
        cls.tested = {}
        for name in cls.programs:
            expect = cls.SHARED.get(name, name[:-3] + ".expect")
            if expect in cls.files and name not in cls.WRONG:
                cls.tested[name] = expect

    def read(self, name, expect):
        clauses = parse(load(name))
        true, false = diagnose.read_expectations(
            load(expect), Program(clauses).arity)
        return clauses, true, false

    def test_every_program_is_tested_or_says_why_not(self):
        groups = [set(self.tested), set(self.WRONG), self.REFUSED,
                  self.VIOLATING, set(self.EXEMPT)]
        self.assertEqual(sorted(n for g in groups for n in g),
                         self.programs)
        used = set(self.tested.values()) | set(self.WRONG.values())
        self.assertEqual({f for f in self.files if f.endswith(".expect")}
                         - used, set())
        for name in self.REFUSED:
            with self.subTest(name), self.assertRaises(DatalogError):
                diagnose.run(parse(load(name)))
        for name in self.VIOLATING:
            with self.subTest(name):
                self.assertTrue(run_program(load(name)).violations())

    def test_programs_derive_what_they_should(self):
        for name, expect in sorted(self.tested.items()):
            with self.subTest(name):
                clauses, true, false = self.read(name, expect)
                self.assertTrue(true or false)
                oracle = diagnose.Oracle(diagnose.run(clauses), true, false)
                self.assertEqual(oracle.symptoms(), ([], []))

    def test_the_drafts_are_caught(self):
        for name, expect in sorted(self.WRONG.items()):
            with self.subTest(name):
                clauses, true, false = self.read(name, expect)
                oracle = diagnose.Oracle(diagnose.run(clauses), true, false)
                self.assertTrue(any(oracle.symptoms()))

    def survivors(self, name):
        result = mutation.mutation_test(*self.read(name, self.tested[name]))
        return [m for m in result["survived"] if m[3]]

    def test_no_changed_answer_goes_unnoticed(self):
        for name in sorted(set(self.tested) - self.SLOW):
            with self.subTest(name):
                loud = self.survivors(name)
                if name in self.GAPS:
                    self.assertTrue(loud)
                else:
                    self.assertEqual(
                        [(k, str(old), str(new)) for k, old, new, _ in loud],
                        [])

    @unittest.skipUnless(os.environ.get("TINY_DATALOG_LESSONS"),
                         "set TINY_DATALOG_LESSONS=1 to run")
    def test_no_changed_answer_goes_unnoticed_in_from_start(self):
        self.assertEqual(self.survivors("from-start.dl"), [])

    @unittest.skipUnless(os.environ.get("TINY_DATALOG_LESSONS"),
                         "set TINY_DATALOG_LESSONS=1 to run")
    def test_no_changed_answer_goes_unnoticed_in_supply_chain(self):
        self.assertEqual(self.survivors("supply-chain.dl"), [])


class LearningLessonExerciseTests(unittest.TestCase):
    """The runnable answers of lessons 25-27, and the numbers their
    answer files quote."""

    cli = staticmethod(run_cli)

    def test_lesson25_sibling_and_noise(self):
        r = self.cli("foil.py", "programs/kinship.dl", "--examples",
                     "exercises/25-sibling.examples")
        self.assertEqual(r.returncode, 3)
        self.assertIn("+ sibling(Y, X)            gain  22.53   6+ 0-",
                      r.stdout)
        self.assertIn("0 of 6 positive examples derived, 0 of 75 negative",
                      r.stdout)
        r = self.cli("foil.py", "programs/kinship.dl", "--examples",
                     "exercises/25-noisy.examples")
        self.assertEqual(r.returncode, 3)
        self.assertIn("+ ancestor(Z, Y)           gain  15.35   9+ 1-",
                      r.stdout)
        self.assertIn("ancestor(X, Y) :- parent(X, Z), ancestor(Z, Y), "
                      "parent(U, Y).   covers 9", r.stdout)
        self.assertIn("17 of 18 positive examples derived, 0 of 63 negative",
                      r.stdout)

    def test_lesson25_specialising_is_containment(self):
        rule = lambda s: parse(s)[0]
        general = rule("grandparent(X, Y) :- parent(X, Z), parent(U, Y).")
        learned = rule("grandparent(X, Y) :- parent(X, Z), parent(Z, Y).")
        self.assertTrue(containment.contains(general, learned))
        self.assertFalse(containment.contains(learned, general))
        right = rule("ancestor(X, Y) :- parent(X, Z), ancestor(Z, Y).")
        left = rule("ancestor(X, Y) :- ancestor(X, Z), parent(Z, Y).")
        self.assertFalse(containment.contains(right, left))
        self.assertFalse(containment.contains(left, right))

    def test_lesson26_round_one_and_the_missing_rule(self):
        engine = diagnose.run(parse(load("kinship.dl")))
        _t, pos, neg, _c = foil.read_examples(
            load("ancestor-sparse.examples"), engine)
        rules = synthesis.candidates({"parent": 2, "ancestor": 2}, "ancestor")
        job = synthesis.Synthesiser(parse(load("kinship.dl")), rules,
                                    "ancestor", pos, neg)
        clause = job.why_not(set(), ("ada", "ben"))
        self.assertEqual(clause, [2, 3, 33, 34, 35, 36, 37, 38, 39, 40])
        only_parent = [i for i, r in enumerate(rules, 1)
                       if all(l.atom.pred == "parent" for l in r.body)]
        self.assertEqual(only_parent, [2, 3] + list(range(32, 41)))
        self.assertEqual(str(rules[31]),
                         "ancestor(X, Y) :- parent(X, Y), parent(Y, X).")
        self.assertEqual(str(rules[28]),
                         "ancestor(X, Y) :- ancestor(Z, Y), parent(X, Z).")
        r = self.cli("synthesis.py", "programs/kinship.dl", "--examples",
                     "programs/sg.examples", "--candidates",
                     "exercises/26-sg.candidates", "-t")
        self.assertEqual(r.returncode, 3)
        self.assertIn("8 rounds, 15 constraints, 64 evaluations", r.stdout)
        self.assertIn("missing sg(dov, fay): require one of {r8}", r.stdout)

    def test_lesson27_chain_refusal_and_silent_mutants(self):
        r = self.cli("diagnose.py", "programs/access-draft.dl", "--against",
                     "programs/access.dl", "--wrong",
                     "allowed(alice, delete, company)")
        self.assertEqual(r.stdout.count("should not hold"), 4)
        self.assertIn("=> the rule at fault: has(U, R, F) :- parent(O, F), "
                      "has(U, R, O).", r.stdout)
        r = self.cli("diagnose.py", "programs/access-draft.dl", "--against",
                     "programs/access.dl", "--wrong",
                     "can(alice, view, company)")
        self.assertIn("is called wrong, but programs/access.dl derives it",
                      r.stderr)
        # each silent mutant differs from the original once its fact is
        # there (or gone)
        from tiny_datalog.datalog import assume
        base = parse(load("access.dl"))
        for script, old, new, fact in (
                ("grant(payroll, owner, eng).",
                 "can(U, delete, O) :- user(U), has(U, owner, O).",
                 "can(U, delete, O) :- has(U, owner, O).",
                 ("can", ("eng", "delete", "payroll"))),
                ("hr_feed_current~.",
                 "allowed(U, A, O) :- can(U, A, O), hr_feed_current, "
                 "not suspended(U).",
                 "allowed(U, A, O) :- can(U, A, O), not suspended(U).",
                 ("allowed", ("alice", "delete", "roadmap")))):
            with self.subTest(script=script):
                changed = assume(base, script)
                mutant = [parse(new)[0] if str(c) == old else c
                          for c in changed]
                self.assertNotIn(fact[1], diagnose.run(changed).rels.get(
                    fact[0], ()))
                self.assertIn(fact[1], diagnose.run(mutant).rels[fact[0]])

    def test_lesson27_comparisons_and_a_second_family(self):
        with open(os.path.join(HERE, "exercises", "27-sibling.dl")) as fh:
            result = mutation.mutation_test(parse(fh.read()))
        self.assertEqual((result["killed"], len(result["survived"]),
                          result["equivalent"], result["stillborn"]),
                         (0, 17, [], 13))
        self.assertIn(("comparison", "sibling(X, Y) :- parent(P, X), "
                       "parent(P, Y), X = Y."),
                      [(m[0], str(m[2])) for m in result["survived"]])
        e = run_program(load("kinship.dl") + "parent(zed, yan). "
                        "sg(X, X) :- parent(X, Y). "
                        "sg(X, Y) :- parent(P, X), parent(Q, Y), sg(P, Q).")
        self.assertEqual({t for t in e.rels["sg"] if "yan" in t or "zed" in t},
                         {("yan", "yan"), ("zed", "zed")})
        # the learned rules, held against examples they never saw
        true, false = diagnose.read_expectations(load("ancestor.examples"))
        o = diagnose.Oracle(diagnose.run(parse(load("ancestor-learned.dl"))),
                            true, false)
        self.assertEqual(o.symptoms(), ([], []))
        result = mutation.mutation_test(
            parse(load("ancestor-learned.dl")),
            *diagnose.read_expectations(load("ancestor-sparse.examples")))
        self.assertEqual((result["killed"], result["survived"]), (7, []))
