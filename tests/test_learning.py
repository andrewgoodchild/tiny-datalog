"""Learning, diagnosing and mutation-testing rules (lessons 25-27)."""

import os
import random
import subprocess
import sys
import tempfile
import unittest

from tiny_datalog import containment, diagnose, foil, mutation, synthesis
from tiny_datalog.datalog import (
    DatalogError, Literal, parse, run_program, SafetyError, validate)
from tests.helpers import HERE, chain, load, program_file, query_atom, run_cli


class DiagnoseTests(unittest.TestCase):
    """Algorithmic debugging (lesson 27): a wrong or missing answer is
    traced to the rule at fault, and the search says so when the oracle
    cannot settle it."""

    @staticmethod
    def oracle(text, true=(), false=(), reference=None, ask=None):
        engine = diagnose.run(parse(text))
        ref = diagnose.run(parse(reference)) if reference else None
        return diagnose.Oracle(
            engine, true, [query_atom(q) for q in false], ref, ask)

    def test_wrong_answer_with_true_premises_convicts_its_rule(self):
        o = self.oracle(load("lending-draft2.dl"),
                        false=["may_borrow(kim)"])
        f = diagnose.locate(o, "wrong", "may_borrow", ("kim",))
        self.assertEqual((f.kind, str(f.rule), f.subst),
                         ("rule", "may_borrow(P) :- staff(P).", {"P": "kim"}))
        self.assertEqual(diagnose.verdict_lines(f), [
            "may_borrow(kim) should not hold   [via may_borrow(P) :- "
            "staff(P).]",
            "=> the rule at fault: may_borrow(P) :- staff(P).",
            "   its body is true and its head is false at P = kim"])

    def test_blame_descends_through_wrong_premises_to_the_culprit(self):
        o = self.oracle(load("access-draft.dl"),
                        reference=load("access.dl"))
        f = diagnose.locate(o, "wrong", "can", ("alice", "delete", "company"))
        self.assertEqual(f.kind, "rule")
        self.assertEqual(str(f.rule),
                         "has(U, R, F) :- parent(O, F), has(U, R, O).")
        self.assertEqual(len(f.trail), 3)       # can, has, has
        self.assertEqual(f.subst, {"U": "alice", "R": "owner",
                                   "F": "eng_folder", "O": "roadmap"})

    def test_missing_answer_ends_at_an_uncovered_fact(self):
        o = self.oracle(load("access-draft.dl"),
                        reference=load("access.dl"))
        f = diagnose.locate(o, "missing", "can", ("bob", "view", "roadmap"))
        self.assertEqual((f.kind, f.pred, f.tup),
                         ("uncovered", "has", ("bob", "viewer", "roadmap")))
        self.assertEqual(f.unsure, [])
        self.assertIn("no rule for has/3 has a true body", f.trail[-1])

    def test_one_edit_is_two_findings_however_many_symptoms(self):
        o = self.oracle(load("access-draft.dl"),
                        reference=load("access.dl"))
        wrong, missing = o.symptoms()
        self.assertEqual((len(wrong), len(missing)), (18, 19))
        groups = diagnose.diagnose(o)
        self.assertEqual([(g[0].kind, len(g[1]), len(g[2])) for g in groups],
                         [("rule", 18, 0), ("uncovered", 0, 19)])
        # the reference agrees with itself
        same = self.oracle(load("access.dl"), reference=load("access.dl"))
        self.assertEqual(same.symptoms(), ([], []))

    def test_a_silent_oracle_is_reported_not_guessed_at(self):
        true, false = diagnose.read_expectations(load("access.expect"))
        engine = diagnose.run(parse(load("access-draft.dl")))
        o = diagnose.Oracle(engine, true, false)
        wrong, missing = o.symptoms()
        self.assertEqual(wrong, [("can", ("alice", "delete", "company"))])
        self.assertEqual(missing, [("can", ("bob", "view", "roadmap"))])
        f = diagnose.locate(o, "wrong", *wrong[0])
        self.assertEqual(f.kind, "unsure")
        self.assertEqual(f.unsure, ["has(alice, owner, company) is wrong"])
        self.assertIn("unless the fault is one step further down",
                      diagnose.verdict_lines(f)[-1])
        f = diagnose.locate(o, "missing", *missing[0])
        self.assertEqual((f.kind, f.pred), ("uncovered", "can"))
        self.assertEqual(f.unsure, ["has(bob, viewer, roadmap) is missing"])

    def test_a_silent_oracle_on_a_negated_premise_is_reported_too(self):
        engine = diagnose.run(parse(
            "item(a). flag(b). bad(X) :- flag(X). "
            "ok(X) :- item(X), not bad(X)."))
        o = diagnose.Oracle(engine, false=[query_atom("ok(a)")])
        f = diagnose.locate(o, "wrong", "ok", ("a",))
        # nobody has said whether bad(a) should hold, and it has a rule
        self.assertEqual((f.kind, f.unsure), ("unsure", ["bad(a) is missing"]))

    def test_asking_settles_what_the_expectations_left_open(self):
        truth = diagnose.run(parse(load("access.dl")))
        asked = []

        def ask(question):
            asked.append(question)
            atom = query_atom(question)
            return tuple(a.value for a in atom.args) in truth.rels[atom.pred]

        true, false = diagnose.read_expectations(load("access.expect"))
        o = diagnose.Oracle(diagnose.run(parse(load("access-draft.dl"))),
                            true, false, ask=ask)
        groups = diagnose.diagnose(o)
        self.assertEqual([(g[0].kind, g[0].unsure) for g in groups],
                         [("rule", []), ("uncovered", [])])
        self.assertEqual(str(groups[0][0].rule),
                         "has(U, R, F) :- parent(O, F), has(U, R, O).")
        self.assertEqual(groups[1][0].pred, "has")
        # only derived facts are asked about: the data is taken as given
        self.assertEqual(asked, [
            "has(alice, owner, company)", "has(alice, owner, eng_folder)",
            "has(alice, owner, roadmap)", "has(bob, viewer, roadmap)",
            "has(bob, editor, roadmap)"])

    def test_negation_sends_the_search_to_the_other_side(self):
        # ok(a) is wrong because bad(a) is missing; bad has no rule that
        # covers it
        text = ("item(a). flag(b). bad(X) :- flag(X). "
                "ok(X) :- item(X), not bad(X).")
        o = self.oracle(text, true=[("bad", ("a",))], false=["ok(a)"])
        f = diagnose.locate(o, "wrong", "ok", ("a",))
        self.assertEqual((f.kind, f.pred, f.tup), ("uncovered", "bad", ("a",)))
        self.assertEqual(len(f.trail), 2)
        # ok(b) is missing because bad(b) is wrongly derived
        o = self.oracle(text, true=[("ok", ("b",))], false=["bad(b)"])
        # (ok(b) has no item(b): state it, so the body can be true)
        o = self.oracle("item(b). " + text, true=[("ok", ("b",))],
                        false=["bad(b)"])
        f = diagnose.locate(o, "missing", "ok", ("b",))
        self.assertEqual((f.kind, str(f.rule)),
                         ("rule", "bad(X) :- flag(X)."))

    def test_wrong_data_is_told_apart_from_wrong_rules(self):
        text = "e(a, b). e(b, c). p(X, Y) :- e(X, Y). p(X, Z) :- e(X, Y), p(Y, Z)."
        # the reference lacks e(b, c): the draft's fact is the fault
        o = self.oracle(text, reference="e(a, b). p(X, Y) :- e(X, Y). "
                                        "p(X, Z) :- e(X, Y), p(Y, Z).")
        f = diagnose.locate(o, "wrong", "p", ("a", "c"))
        self.assertEqual((f.kind, f.pred, f.tup), ("fact", "e", ("b", "c")))
        self.assertIn("the data is wrong, not a rule",
                      diagnose.verdict_lines(f)[-1])
        # an expected fact of a predicate with no rules is simply absent
        o = self.oracle(text, true=[("e", ("c", "d"))])
        f = diagnose.locate(o, "missing", "e", ("c", "d"))
        self.assertEqual(f.kind, "absent")
        self.assertIn("the data is incomplete",
                      diagnose.verdict_lines(f)[-1])

    def test_aggregates_end_the_search_honestly(self):
        o = self.oracle("c(a, 1). c(a, 2). t(X, sum(V)) :- c(X, V).",
                        false=["t(a, 3)"])
        f = diagnose.locate(o, "wrong", "t", ("a", 3))
        self.assertEqual(f.kind, "aggregate")
        self.assertIn("--explain t(a, 3)", diagnose.verdict_lines(f)[-1])

    def test_a_long_chain_of_blame_is_a_loop_not_a_recursion(self):
        n = 1200                    # deeper than Python's recursion limit
        text = chain(n) + "reach(n1). reach(Y) :- reach(X), edge(X, Y)."
        engine = diagnose.run(parse(text))
        # nothing should be reachable: the blame runs the whole chain
        # back to the one stated fact
        o = diagnose.Oracle(engine, false=[query_atom("reach(X)")])
        f = diagnose.locate(o, "wrong", "reach", ("n%d" % n,))
        self.assertEqual((f.kind, f.tup), ("fact", ("n1",)))
        self.assertEqual(len(f.trail), n)

    def test_expectations_are_facts_and_single_atom_denials(self):
        true, false = diagnose.read_expectations(
            "p(a). :- p(b). :- q(X, c).", {"p": 1, "q": 2})
        self.assertEqual(true, {("p", ("a",))})
        self.assertEqual([str(a) for a in false], ["p(b)", "q(X, c)"])
        for bad in ("p(X) :- q(X).", ":- p(a), q(a).", ":- not p(a).",
                    "p(a)~.", ":- X < 3."):
            with self.subTest(text=bad):
                with self.assertRaises(DatalogError):
                    diagnose.read_expectations(bad)
        with self.assertRaises(SafetyError):        # arity is checked
            diagnose.read_expectations("p(a, b).", {"p": 1})

    def test_cli_reports_and_exit_codes(self):
        cli = run_cli
        r = cli("diagnose.py", "programs/access-draft.dl",
                "--against", "programs/access.dl")
        self.assertEqual(r.returncode, 3, r.stderr)
        self.assertIn("18 wrong answers, 19 missing", r.stdout)
        self.assertIn("and 15 more", r.stdout)
        r = cli("diagnose.py", "programs/lending-checked.dl",
                "--expect", "programs/lending.expect")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("agrees with everything stated", r.stdout)
        # a symptom has to be one: derived if wrong, absent if missing,
        # and not contradicted by the reference
        for args, message in (
                (["--wrong", "may_borrow(jon)"], "is not derived"),
                (["--missing", "may_borrow(iris)"], "is derived"),
                (["--wrong", "may_borrow(P)"], "one ground fact"),
                (["--against", "programs/lending.dl",
                  "--wrong", "may_borrow(iris)"], "is called wrong, but")):
            with self.subTest(args=args):
                r = cli("diagnose.py", "programs/lending.dl", *args)
                self.assertEqual(r.returncode, 1)
                self.assertIn(message, r.stderr)
                self.assertNotIn("Traceback", r.stderr)
        r = cli("diagnose.py", "programs/lending.dl")
        self.assertEqual(r.returncode, 2)       # nothing to check against
        self.assertIn("say what should be true", r.stderr)

    def test_cli_asks_on_the_terminal_and_survives_end_of_input(self):
        cmd = [sys.executable, os.path.join(HERE, "diagnose.py"),
               "programs/access-draft.dl", "--expect",
               "programs/access.expect", "--ask"]
        r = subprocess.run(cmd, input="n\nmaybe\nn\ny\ny\nn\n",
                           capture_output=True, text=True, cwd=HERE)
        self.assertEqual(r.returncode, 3, r.stderr)
        self.assertEqual(r.stdout.count("true? [y/n]"), 6)   # one re-asked
        self.assertIn("F = eng_folder, O = roadmap, R = owner, U = alice",
                      r.stdout)
        self.assertNotIn("unless the fault", r.stdout)
        r = subprocess.run(cmd, input="", capture_output=True, text=True,
                           cwd=HERE)
        self.assertEqual(r.returncode, 3, r.stderr)
        self.assertIn("unless the fault is one step further down", r.stdout)

    def test_a_propositional_culprit_has_no_bindings_to_show(self):
        engine = diagnose.run(parse("q. p :- q."))
        true, false = diagnose.read_expectations(":- p.")
        ((finding, _wrong, _missing),) = diagnose.diagnose(
            diagnose.Oracle(engine, true, false))
        self.assertEqual(diagnose.verdict_lines(finding)[-1],
                         "   its body is true and its head is false")


class MutationTests(unittest.TestCase):
    """Mutation testing for rules (lesson 27): what the tests would
    notice, and the equivalent mutants containment proves away."""

    def test_every_kind_of_edit_is_made(self):
        clauses = parse("e(1, 2). :- p(X, X). "
                        "p(X, Y) :- e(X, Y), not q(Y), X < Y.")
        found = list(mutation.mutants(clauses))
        self.assertEqual({(kind, i) for kind, i, _new in found},
                         {(k, 2) for k in ("drop-rule", "swap-args",
                                           "drop-literal", "negate",
                                           "comparison")})
        texts = {str(new) for _k, _i, new in found if new}
        for expected in ("p(Y, X) :- e(X, Y), not q(Y), X < Y.",
                         "p(X, Y) :- e(Y, X), not q(Y), X < Y.",
                         "p(X, Y) :- not q(Y), X < Y.",
                         "p(X, Y) :- e(X, Y), q(Y), X < Y.",
                         "p(X, Y) :- not e(X, Y), not q(Y), X < Y.",
                         "p(X, Y) :- e(X, Y), not q(Y), X <= Y.",
                         "p(X, Y) :- e(X, Y), not q(Y)."):
            self.assertIn(expected, texts)
        # a one-literal body is not dropped to nothing, an aggregate
        # head is not rearranged, and repeated arguments do not swap
        texts = {str(new) for _k, _i, new in mutation.mutants(parse(
            "t(X, sum(V)) :- c(X, V). r(X) :- s(X, X)."))if new}
        self.assertEqual(texts, {"t(X, sum(V)) :- c(V, X).",
                                 "t(X, sum(V)) :- not c(X, V).",
                                 "r(X) :- not s(X, X)."})

    def test_constraints_alone_cannot_see_a_missing_rule(self):
        clauses = parse(load("lending-checked.dl"))
        result = mutation.mutation_test(clauses)
        self.assertEqual((result["killed"], len(result["survived"]),
                          len(result["equivalent"]), result["stillborn"]),
                         (6, 4, 0, 5))
        self.assertEqual(mutation.score(result), 60)
        self.assertEqual([m[0] for m in result["survived"]],
                         ["drop-rule", "swap-args", "drop-rule", "drop-rule"])
        self.assertEqual(mutation.cover(result["survived"]),
                         [("has_overdue(jon).", 2), ("may_borrow(iris).", 1),
                          ("may_borrow(lena).", 1)])
        true, false = diagnose.read_expectations(load("lending.expect"))
        result = mutation.mutation_test(clauses, true, false)
        self.assertEqual((result["killed"], result["survived"]), (10, []))
        self.assertEqual(mutation.score(result), 100)

    def test_survivors_come_in_two_kinds_and_a_short_cover(self):
        clauses = parse(load("access.dl"))
        true, false = diagnose.read_expectations(load("access.expect"))
        result = mutation.mutation_test(clauses, true, false)
        self.assertEqual((result["killed"], len(result["survived"]),
                          result["stillborn"]), (44, 27, 26))
        silent = [m for m in result["survived"] if not m[3]]
        self.assertEqual([str(m[2]) for m in silent], [
            "can(U, delete, O) :- has(U, owner, O).",
            "allowed(U, A, O) :- can(U, A, O), not suspended(U)."])
        picks = mutation.cover(result["survived"])
        self.assertEqual(picks, [("allowed(dana, view, payroll).", 16),
                                 ("allowed_open(alice, view, handbook).", 8),
                                 (":- allowed_open(bob, view, company).", 1)])
        # the cover does what it says: with those three expectations
        # added, only the two silent mutants are left
        more_true, more_false = diagnose.read_expectations(
            " ".join(p for p, _n in picks))
        result = mutation.mutation_test(clauses, true | more_true,
                                        false + more_false)
        self.assertEqual([m[3] for m in result["survived"]], [set(), set()])

    def test_equivalent_mutants_are_proved_and_not_scored(self):
        result = mutation.mutation_test(parse(load("minimise.dl")))
        self.assertEqual(
            [(m[0], str(m[2])) for m in result["equivalent"]],
            [("drop-literal", "has_edge(X, Y) :- edge(X, Y)."),
             ("drop-literal", "two_hop(X) :- edge(X, Y), edge(Y, Z).")])
        self.assertEqual((result["killed"], len(result["survived"])), (0, 28))
        self.assertEqual(mutation.score(result), 0)
        # a rule another rule contains can be dropped, on any database
        result = mutation.mutation_test(parse(
            "e(a, b). p(X) :- e(X, Y). p(X) :- e(X, Y), e(Y, Z)."))
        self.assertIn(("drop-rule", "p(X) :- e(X, Y), e(Y, Z).", None),
                      [(m[0], str(m[1]), m[2]) for m in result["equivalent"]])
        # ...but negation and comparisons are outside the theory, so an
        # edit there is never called equivalent
        clauses = parse("e(a, b). p(X) :- e(X, Y), X != Y.")
        self.assertFalse(mutation.proved_same(
            clauses, 1, parse("p(X) :- e(X, Y), X != Y.")[0]))
        self.assertEqual(mutation.mutation_test(clauses)["equivalent"], [])

    def test_an_empty_score_and_a_failing_program(self):
        self.assertEqual(mutation.score(
            {"killed": 0, "survived": [], "equivalent": []}), 100)
        with self.assertRaisesRegex(DatalogError, "diagnose it first"):
            mutation.mutation_test(parse(load("lending-draft2-checked.dl")))
        true, false = diagnose.read_expectations(load("lending.expect"))
        with self.assertRaisesRegex(DatalogError, "diagnose it first"):
            mutation.mutation_test(parse(load("lending-draft2.dl")),
                                   true, false)

    def test_cli(self):
        cli = run_cli
        r = cli("mutation.py", "programs/lending-checked.dl")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("10 mutants: 6 killed, 4 survived, 0 equivalent   "
                      "(score 60%)", r.stdout)
        self.assertIn("% kills 2", r.stdout)
        self.assertNotIn("drop-rule", r.stdout)
        r = cli("mutation.py", "programs/lending-checked.dl", "-v")
        self.assertIn("  swap-args     has_overdue(P) :- overdue(P, _).\n"
                      "            ->  has_overdue(P) :- overdue(_, P).",
                      r.stdout)
        r = cli("mutation.py", "programs/minimise.dl")
        self.assertIn("2 equivalent on every database, by containment",
                      r.stdout)
        self.assertIn("5 survived by changing no answer", r.stdout)
        r = cli("mutation.py", "programs/lending-draft2-checked.dl")
        self.assertEqual(r.returncode, 1)
        self.assertIn("error: the program fails its own", r.stderr)


class FoilTests(unittest.TestCase):
    """FOIL (lesson 25): rules learned a literal at a time by
    information gain, and the ways that goes wrong."""

    @staticmethod
    def learn(program, examples, **kw):
        import contextlib, io
        clauses = parse(program)
        engine = diagnose.run(clauses)
        target, pos, neg, closed = foil.read_examples(examples, engine)
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            rules, left = foil.Foil(engine, target, pos, neg, verbose=True,
                                    **kw).learn()
        got, bad = foil.check(clauses, rules, target, pos, neg)
        return ([str(r) for r in rules], left, (len(got), len(bad)),
                out.getvalue(), (len(pos), len(neg), closed))

    def test_examples_of_two_arities_are_refused(self):
        engine = diagnose.run(parse("q(a)."))
        with self.assertRaisesRegex(DatalogError, "more than one arity"):
            foil.read_examples("p(a). :- p(a, b).", engine)

    def test_learned_rules_are_held_to_the_programs_constraints(self):
        import contextlib, io
        clauses = parse("q(a). q(b). t(c). old(a). :- p(b). :- old(a).")
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            fits = foil.report(clauses, parse("p(X) :- q(X)."), "p",
                               {("a",)}, {("c",)})
            fine = foil.report(clauses, parse("p(a) :- q(a)."), "p",
                               {("a",)}, {("c",)})
        # every example is reproduced, and the program's own test fails;
        # a constraint that was broken before learning is not blamed
        self.assertEqual((fits, fine), (False, True))
        self.assertEqual(
            [l for l in out.getvalue().splitlines() if "violates" in l],
            ["violates the program's constraint: :- p(b)."])

    def test_grandparent_and_its_gains(self):
        rules, left, ran, out, sizes = self.learn(
            load("kinship.dl"), load("grandparent.examples"))
        self.assertEqual(rules,
                         ["grandparent(X, Y) :- parent(X, Z), parent(Z, Y)."])
        self.assertEqual((left, ran, sizes), (set(), (6, 0), (6, 75, True)))
        # the numbers the lesson works through by hand
        self.assertIn("+ parent(X, Z)             gain   5.44   10+ 62-", out)
        self.assertIn("+ parent(Z, Y)             gain  17.09   6+ 0-", out)

    def test_recursion_is_learned_from_complete_examples(self):
        rules, left, ran, out, sizes = self.learn(
            load("kinship.dl"), load("ancestor.examples"), trace=5)
        self.assertEqual(rules, [
            "ancestor(X, Y) :- parent(X, Y).",
            "ancestor(X, Y) :- parent(X, Z), ancestor(Z, Y)."])
        self.assertEqual((left, ran, sizes), (set(), (17, 0), (17, 64, True)))
        self.assertIn("  parent(X, Y)             gain  18.02   8+ 0-", out)
        self.assertIn("  ancestor(Z, Y)           gain  16.72   9+ 0-", out)

    def test_a_true_rule_that_derives_nothing(self):
        rules, left, ran, _out, sizes = self.learn(
            load("kinship.dl"), load("sg.examples"))
        self.assertEqual(rules, ["sg(X, Y) :- sg(Y, X)."])
        # FOIL believes it covered everything; running it says otherwise
        self.assertEqual((left, ran, sizes), (set(), (0, 0), (23, 58, True)))
        r = run_cli(
            "foil.py", "programs/kinship.dl", "--examples",
            "programs/sg.examples")
        self.assertEqual(r.returncode, 3)
        self.assertIn("warning: sg can never hold", r.stdout)
        self.assertIn("0 of 23 positive examples derived", r.stdout)

    def test_sparse_examples_are_fitted_without_recursion(self):
        rules, left, ran, out, sizes = self.learn(
            load("kinship.dl"), load("ancestor-sparse.examples"))
        # every example is covered, case by case, with no recursion
        self.assertEqual(rules, [
            "ancestor(X, Y) :- parent(X, Y).",
            "ancestor(X, Y) :- parent(X, Z), parent(Z, U), parent(U, V), "
            "parent(W, Y).",
            "ancestor(X, Y) :- parent(X, Z), parent(Z, Y)."])
        self.assertEqual((left, ran, sizes), (set(), (6, 0), (6, 6, False)))
        # once no negative is covered, the literal that binds Y is the
        # one keeping the most positives, whatever its name
        self.assertIn("+ parent(W, Y)             gain   0.00   6+ 0-", out)
        # the shipped copy is what was learned, it is right on this
        # tree, and one fact from another family shows it is not right
        shipped = [str(c) for c in parse(load("ancestor-foil.dl")) if c.body]
        self.assertEqual(shipped, rules)
        truth = {t for _p, t in diagnose.read_expectations(
            load("ancestor.examples"))[0]}
        self.assertEqual(run_program(load("ancestor-foil.dl"))
                         .rels["ancestor"], truth)
        for name, answers in (("ancestor-foil.dl", 1),
                              ("ancestor-learned.dl", 0)):
            e = run_program(load(name) + "parent(zed, yan).")
            self.assertEqual(len(e.query("ancestor(ada, yan)")), answers)

    def test_pruning_drops_a_literal_a_later_one_replaced(self):
        engine = diagnose.run(parse(load("kinship.dl")))
        f = foil.Foil(engine, "t", {("ada", "dov")}, {("ben", "ada")},
                      verbose=True)
        lits = [Literal(query_atom(a)) for a in
                ("parent(X, Z)", "parent(Z, U)", "parent(Z, Y)")]
        import contextlib, io
        with contextlib.redirect_stdout(io.StringIO()) as out:
            kept = f._prune(list(lits))
        self.assertEqual([str(l) for l in kept],
                         ["parent(X, Z)", "parent(Z, Y)"])
        self.assertIn("- parent(Z, U)", out.getvalue())

    def test_learned_rules_are_always_safe(self):
        # six negatives are excluded before Y is bound; the search must
        # go on until it is, or the engine would refuse the rule
        for name in ("ancestor-sparse.examples", "ancestor.examples",
                     "grandparent.examples", "sg.examples"):
            rules = self.learn(load("kinship.dl"), load(name))[0]
            validate(parse(load("kinship.dl") + " ".join(rules)))
        # `not` is offered over bound variables only, and is used
        rules, left, ran, _out, _s = self.learn(
            "p(a). p(b). p(c). q(a). z(d).", "r(b). r(c).")
        self.assertEqual(rules, ["r(X) :- p(X), not q(X)."])
        self.assertEqual((left, ran), (set(), (2, 0)))

    def test_candidates_respect_the_search_space(self):
        engine = diagnose.run(parse("e(a, b). u(a)."))
        f = foil.Foil(engine, "t", {("a", "b")}, {("b", "a")})
        texts = {str(l) for l in f.candidates([], ["X", "Y"])}
        self.assertIn("e(X, Z)", texts)            # one new variable
        self.assertIn("not e(X, Y)", texts)
        self.assertIn("t(Y, X)", texts)            # recursion, bound only
        for absent in ("t(X, Y)",                  # the head itself
                       "t(X, Z)",                  # recursion on a new variable
                       "not t(Y, X)",              # negating the target
                       "not e(X, Z)",              # unsafe
                       "e(Z, U)",                  # says nothing about X or Y
                       "e(X, X)"):
            self.assertNotIn(absent, texts)
        self.assertEqual(len(texts), 2 + 4 + 4 + 2 + 1)  # u, not u, e, not e, t

    def test_examples_are_checked(self):
        engine = diagnose.run(parse(load("kinship.dl")))
        for text, message in (
                ("p(a). q(b).", "one predicate"),
                (":- p(a).", "at least one of them positive"),
                ("p(a). :- p(X).", "one ground fact"),
                ("p(a). :- p(a).", "both positive and negative")):
            with self.subTest(text=text):
                with self.assertRaisesRegex(DatalogError, message):
                    foil.read_examples(text, engine)
        with self.assertRaisesRegex(DatalogError, "already has rules"):
            foil.read_examples("ancestor(abe, bob).",
                               diagnose.run(parse(load("family.dl"))))
        with self.assertRaisesRegex(DatalogError, "closed world has 9\\*\\*2"):
            foil.read_examples("p(ada, ben).", engine, limit=80)
        target, pos, neg, closed = foil.read_examples(
            "p(ada, ben). :- p(ben, ada).", engine)
        self.assertEqual((target, pos, neg, closed),
                         ("p", {("ada", "ben")}, {("ben", "ada")}, False))

    def test_max_body_bounds_the_rule(self):
        rules, left, _ran, out, _s = self.learn(
            load("kinship.dl"), load("grandparent.examples"), max_body=1)
        self.assertEqual((rules, len(left)), ([], 6))
        self.assertIn("giving up", out)

    def test_learning_is_silent_unless_asked(self):
        import contextlib, io
        engine = diagnose.run(parse(load("kinship.dl")))
        target, pos, neg, _closed = foil.read_examples(
            load("grandparent.examples"), engine)
        with contextlib.redirect_stdout(io.StringIO()) as out:
            rules, left = foil.Foil(engine, target, pos, neg).learn()
        self.assertEqual((len(rules), left, out.getvalue()), (1, set(), ""))

    def test_a_conflict_between_mixed_types_is_reported(self):
        engine = diagnose.run(parse("p(a). p(1)."))
        with self.assertRaisesRegex(DatalogError, r"negative: t\(1\)"):
            foil.read_examples("t(a). t(1). :- t(a). :- t(1).", engine)

    def test_names_do_not_run_out(self):
        self.assertEqual(foil.variables(16)[12:], ["G", "H", "V1", "V2"])
        self.assertEqual(len(set(foil.variables(40))), 40)
        wide = tuple("abcdefghijklmno")
        engine = diagnose.run(parse("p(%s)." % ", ".join(wide)))
        f = foil.Foil(engine, "t", {wide}, {wide[::-1]})
        self.assertEqual(len(set(f.head.args)), 15)
        # but 29**15 literals are more than anyone will wait for
        with self.assertRaisesRegex(DatalogError, "too wide"):
            f.learn()

    def test_a_constraint_broken_before_can_be_broken_again(self):
        import contextlib, io
        clauses = parse("q(b). q(z). bad(z). bad(b). seen(z). "
                        "s(X) :- seen(X). s(X) :- t(X). :- s(X), bad(X).")
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            anew = foil.report(clauses, parse("t(X) :- q(X)."), "t",
                               {("b",), ("z",)}, set())
            same = foil.report(clauses, parse("t(X) :- seen(X)."), "t",
                               {("z",)}, set())
        self.assertEqual((anew, same), (False, True))
        self.assertEqual(out.getvalue().count("violates"), 1)


class SynthesisTests(unittest.TestCase):
    """Rule selection guided by provenance (lesson 26)."""

    def test_provenance_of_a_deep_derivation_has_no_round_budget(self):
        n = 230         # the semiring engine alone gives up at 200 rounds
        facts = parse("start(n0). " + " ".join(
            "next(n%d, n%d)." % (i, i + 1) for i in range(n)))
        rules = parse("r(X) :- start(X). r(Y) :- r(X), next(X, Y). "
                      "r(X) :- next(X, Y).")
        job = synthesis.Synthesiser(facts, rules, "r", {("n%d" % n,)},
                                    set(), False)
        self.assertEqual(job.why({1, 2}, [("n%d" % n,)]),
                         {("n%d" % n,): frozenset({frozenset({1, 2})})})

    def test_cli_fails_when_the_chosen_rules_break_a_constraint(self):
        with tempfile.TemporaryDirectory() as tmp:
            prog, ex = (os.path.join(tmp, f) for f in ("p.dl", "p.examples"))
            with open(prog, "w") as fh:
                fh.write("parent(a, b). parent(b, c). :- anc(b, c).")
            with open(ex, "w") as fh:
                fh.write("anc(a, b). :- anc(c, a).")
            r = run_cli("synthesis.py", prog,
                                           "--examples", ex)
        self.assertEqual(r.returncode, 3, r.stderr)
        self.assertIn("run for real: 1 of 1 positive examples derived, "
                      "0 of 1 negative\nviolates the program's constraint: "
                      ":- anc(b, c).\n", r.stdout)

    def test_sat_solver(self):
        solve = synthesis.solve
        self.assertEqual(solve([]), set())
        self.assertEqual(solve([[1, 2, 3]]), {1})      # off first, top down
        self.assertEqual(solve([[1, 2, 3], [-1]]), {2})
        self.assertEqual(solve([[1, 2], [-1, -2], [1, 3], [-3]]), {1})
        self.assertIsNone(solve([[1], [-1]]))
        self.assertIsNone(solve([[1, 2], [-1], [-2]]))
        self.assertIsNone(solve([[]]))
        # against brute force, on random small instances
        import itertools as _it
        rng = random.Random(7)
        for _ in range(300):
            n = rng.randint(1, 6)
            clauses = [[rng.choice((-1, 1)) * v for v in rng.sample(
                range(1, n + 1), rng.randint(1, min(3, n)))]
                for _ in range(rng.randint(1, 12))]
            models = [set(v for v, bit in zip(range(1, n + 1), bits) if bit)
                      for bits in _it.product((0, 1), repeat=n)
                      if all(any((l > 0) == (abs(l) in
                                 {v for v, b in zip(range(1, n + 1), bits)
                                  if b}) for l in c) for c in clauses)]
            got = solve(clauses)
            if not models:
                self.assertIsNone(got, clauses)
            else:
                self.assertIn(got, models, clauses)

    def test_candidates_are_safe_connected_minimal_and_counted(self):
        arity = {"parent": 2, "sg": 2}
        sizes = {(b, v): len(synthesis.candidates(arity, "sg", b, v))
                 for b, v in ((1, 1), (2, 1), (2, 2), (3, 1))}
        self.assertEqual(sizes, {(1, 1): 3, (2, 1): 40, (2, 2): 56,
                                 (3, 1): 185})
        rules = synthesis.candidates(arity, "sg", 2, 2)
        texts = [str(r) for r in rules]
        self.assertEqual(len(set(texts)), len(texts))
        validate(parse("parent(a, b). sg(a, b).") + rules)
        for r in rules:
            self.assertEqual(len(containment.minimise(r)), len(r.body))
        self.assertIn("sg(X, Y) :- parent(X, Z), parent(Z, Y).", texts)
        for absent in ("sg(X, Y) :- sg(X, Y).",              # the head
                       "sg(X, Y) :- parent(X, Y), parent(X, Z).",  # redundant
                       "sg(X, Y) :- parent(X, Y), parent(Z, U).",  # unconnected
                       "sg(X, Y) :- parent(X, U), parent(U, Y).",  # a renaming
                       "sg(X, Y) :- parent(X, Z)."):               # unsafe
            self.assertNotIn(absent, texts)

    def test_rule_provenance_is_why_provenance_over_rules(self):
        facts = parse("e(a, b). e(b, c).")
        rules = parse("p(X, Y) :- e(X, Y). p(X, Y) :- e(Y, X). "
                      "p(X, Z) :- p(X, Y), p(Y, Z).")
        job = synthesis.Synthesiser(facts, rules, "p", set(), set())
        why = job.why({1, 2, 3}, [("a", "b"), ("a", "c"), ("b", "a"),
                                  ("a", "a")])
        fs = lambda *sets: frozenset(frozenset(s) for s in sets)
        self.assertEqual(why[("a", "b")], fs({1}))
        self.assertEqual(why[("a", "c")], fs({1, 3}))
        self.assertEqual(why[("b", "a")], fs({2}))
        self.assertEqual(why[("a", "a")], fs({1, 2, 3}))
        # switched off, a rule appears in nobody's provenance
        self.assertEqual(job.why({1, 3}, [("b", "a")])[("b", "a")],
                         frozenset())

    def test_why_not_is_a_sound_and_tight_clause(self):
        facts = parse("e(a, b). e(b, c).")
        rules = parse("p(X, Y) :- e(X, Y). p(X, Y) :- e(Y, X). "
                      "p(X, Z) :- p(X, Y), p(Y, Z). p(X, Y) :- p(Y, X).")
        job = synthesis.Synthesiser(facts, rules, "p", set(), set())
        clause = job.why_not(set(), ("b", "a"))
        self.assertEqual(clause, [2, 4])        # the reverse edge, or symmetry
        self.assertEqual(job.why_not(set(), ("a", "c")), [3])
        # sound: without both, nothing derives it; tight: adding either
        # to everything else does
        rest = {1, 3}
        self.assertNotIn(("b", "a"), job.derived(rest))
        for i in clause:
            self.assertIn(("b", "a"), job.derived(rest | {i}))
        # a fact no subset derives gets the empty clause
        self.assertEqual(job.why_not(set(), ("a", "z")), [])

    def learn(self, examples, rules=None, **kw):
        clauses = parse(load("kinship.dl"))
        engine = diagnose.run(clauses)
        target, pos, neg, _closed = foil.read_examples(load(examples), engine)
        if rules is None:
            rules = synthesis.candidates({"parent": 2, target: 2}, target,
                                         **kw)
        job = synthesis.Synthesiser(clauses, rules, target, pos, neg)
        chosen = job.search()
        if chosen is None:
            return None, job
        picked = [rules[i - 1] for i in sorted(chosen)]
        self.assertEqual(foil.check(clauses, picked, target, pos, neg),
                         (pos, set()))
        return [str(r) for r in picked], job

    def test_recursion_from_a_dozen_examples(self):
        rules, job = self.learn("ancestor-sparse.examples")
        self.assertEqual(rules, [
            "ancestor(X, Y) :- parent(X, Y).",
            "ancestor(X, Y) :- ancestor(X, Z), ancestor(Z, Y)."])
        self.assertEqual((job.rounds, len(job.clauses), job.runs),
                         (5, 7, 219))
        # ...and they are right about the eleven pairs never shown
        engine = diagnose.run(parse(load("kinship.dl")) + parse(
            " ".join(rules)))
        truth = {t for _p, t in diagnose.read_expectations(
            load("ancestor.examples"))[0]}
        self.assertEqual(engine.rels["ancestor"], truth)

    def test_complete_examples_and_a_non_recursive_target(self):
        rules, _job = self.learn("ancestor.examples")
        self.assertEqual(len(rules), 2)
        rules, _job = self.learn("grandparent.examples")
        self.assertEqual(rules,
                         ["grandparent(X, Y) :- parent(X, Z), parent(Z, Y)."])

    def test_the_rule_that_fooled_foil_is_inert_here(self):
        candidates = [c for c in parse(load("sg.candidates")) if c.body]
        self.assertEqual(str(candidates[2]), "sg(X, Y) :- sg(Y, X).")
        rules, job = self.learn("sg.examples", candidates)
        self.assertEqual(rules, [
            "sg(X, X) :- parent(X, Y).",
            "sg(X, Y) :- parent(P, X), parent(Q, Y), sg(P, Q)."])
        self.assertEqual((job.rounds, len(job.clauses)), (4, 3))
        self.assertFalse(any(3 in map(abs, c) for c in job.clauses))

    def test_no_fit_is_a_proof_about_the_candidates(self):
        rules, job = self.learn("ancestor-sparse.examples", max_body=1)
        self.assertIsNone(rules)
        self.assertEqual((job.rounds, len(job.clauses)), (2, 2))
        rules, job = self.learn("sg.examples")
        self.assertIsNone(rules)
        self.assertEqual(job.rounds, 32)

    def test_cli(self):
        cli = run_cli
        r = cli("synthesis.py", "programs/kinship.dl", "--examples",
                "programs/ancestor-sparse.examples", "-t")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("   r6   ancestor(X, Y) :- ancestor(X, Z), "
                      "ancestor(Z, Y).", r.stdout)
        self.assertIn("round 3: try {r2, r5}: 3 wrong, 3 missing", r.stdout)
        self.assertIn("wrong ancestor(dov, ben), derived by {r3}: forbid "
                      "that set", r.stdout)
        self.assertIn("run for real: 6 of 6 positive examples derived, "
                      "0 of 6 negative", r.stdout)
        r = cli("synthesis.py", "programs/kinship.dl", "--examples",
                "programs/ancestor-sparse.examples", "--max-body", "1")
        self.assertEqual(r.returncode, 3)
        self.assertIn("no subset of the candidates fits", r.stdout)
        path = program_file(
            "sg(X, Y) :- parent(P, X), parent(P, Y), not sg(Y, P).")
        try:
            r = cli("synthesis.py", "programs/kinship.dl", "--examples",
                    "programs/sg.examples", "--candidates", path)
            self.assertEqual(r.returncode, 1)
            self.assertIn("candidates must be positive rules", r.stderr)
        finally:
            os.unlink(path)

    def test_candidates_must_be_monotone(self):
        # with an aggregate, "missing with every rule on" does not mean
        # "missing under any subset": t(1) needs the second rule off
        facts = parse("seen(a). seed(b).")
        for text in ("t(count(X)) :- seen(X). seen(b) :- seed(b).",
                     "t(X) :- seen(X), not seed(X)."):
            with self.assertRaisesRegex(DatalogError, "monotonicity"):
                synthesis.Synthesiser(facts, parse(text), "t", {(1,)}, {(2,)})

    def test_too_many_bodies_are_refused_not_enumerated(self):
        for arity, body in (({"t": 15, "p": 15}, 2), ({"t": 2, "p": 2}, 40)):
            with self.assertRaisesRegex(DatalogError, "too many bodies"):
                synthesis.candidates(arity, "t", body, 6)
