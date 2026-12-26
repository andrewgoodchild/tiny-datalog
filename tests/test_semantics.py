"""Stable and well-founded models, open worlds, defeasible logic."""

import os
import random
import re
import unittest

from tiny_datalog import defeasible, subsumption
from tiny_datalog.datalog import (
    DatalogError, Engine, explain, Literal, parse, Program, Rule, run_program,
    SafetyError, StratificationError, stratify)
from tiny_datalog.semantics import stable_models, well_founded
from tests.helpers import HERE, load, run_cli


class SemanticsTests(unittest.TestCase):
    """Stratifiability is syntactic; these tests check the semantic layer
    (stable models, well-founded model) and that the two are not conflated."""

    def test_retractions_are_refused(self):
        for solve in (stable_models, well_founded):
            with self.subTest(solve=solve.__name__):
                with self.assertRaisesRegex(SafetyError, "is an update"):
                    solve(parse("p(a). p(a)~."))

    def test_unstratifiable_program_can_still_have_stable_models(self):
        # The standard example: unstratifiable, yet two stable models.
        clauses = parse(load("win.dl"))
        with self.assertRaises(StratificationError):
            stratify(clauses)
        models = stable_models(clauses)
        win_parts = sorted(tuple(sorted(a for a in m if a[0] == "win"))
                           for m in models)
        self.assertEqual(win_parts,
                         [(("win", ("a",)),), (("win", ("b",)),)])

    def test_p_not_p_has_no_stable_model_and_is_wfs_undefined(self):
        clauses = parse("p :- not p.")
        self.assertEqual(stable_models(clauses), [])
        _true, undef = well_founded(clauses)
        self.assertEqual(undef, {("p", ())})

    def test_stratified_program_has_exactly_its_stratified_model(self):
        text = load("cafe-foodary.dl")
        engine = run_program(text)
        models = stable_models(parse(text))
        self.assertEqual(len(models), 1)
        expected = {(p, t) for p, ts in engine.rels.items() for t in ts}
        self.assertEqual(models[0], expected)


class CafeTests(unittest.TestCase):
    def test_paradox_is_rejected_as_unstratifiable(self):
        with self.assertRaises(StratificationError) as cm:
            run_program(load("cafe-paradox.dl"))
        msg = str(cm.exception)
        self.assertIn("eats_in_cafe", msg)
        self.assertIn("household_cooks", msg)
        # the offending cycle is negation through recursion between the two
        preds = {p for edge in cm.exception.cycle for p in edge[:2]}
        self.assertEqual(preds, {"eats_in_cafe", "household_cooks"})

    def test_paradox_has_no_stable_model(self):
        # The semantic verdict behind the syntactic rejection: this
        # particular program really is paradoxical — no stable model.
        self.assertEqual(stable_models(parse(load("cafe-paradox.dl"))), [])

    def test_paradox_wfs_leaves_exactly_bobs_atoms_undefined(self):
        true, undef = well_founded(parse(load("cafe-paradox.dl")))
        self.assertEqual(undef, {
            ("household_cooks", ("cafe_house",)),
            ("eats_at_home", ("bob",)),
            ("eats_in_cafe", ("bob",)),
        })
        # everyone else's meals are settled
        self.assertIn(("household_cooks", ("house_a",)), true)
        self.assertIn(("eats_at_home", ("alice",)), true)
        self.assertIn(("eats_at_home", ("alan",)), true)
        self.assertIn(("eats_in_cafe", ("carol",)), true)

    def test_constraint_reading_is_stratified_and_flags_only_bob(self):
        # Direct reading: household_cooks derived outright, the
        # program stratifies, and the paradox appears as a data-level
        # integrity violation naming exactly Bob.
        engine = run_program(load("cafe-constraint.dl"))
        self.assertEqual(engine.rels["household_cooks"],
                         {("house_a",), ("cafe_house",)})
        self.assertEqual(engine.rels["eats_at"], {
            ("alice", "house_a"), ("alan", "house_a"),
            ("bob", "cafe_house"), ("carol", "cafe_house")})
        self.assertEqual(engine.rels["violation"], {("bob",)})

    def test_foodary_model_lets_bob_eat_in_the_cafe(self):
        engine = run_program(load("cafe-foodary.dl"))
        self.assertEqual(engine.rels["household_cooks"], {("house_a",)})
        self.assertEqual(engine.rels["eats_at_home"], {("alice",), ("alan",)})
        self.assertEqual(engine.rels["eats_in_cafe"], {("bob",), ("carol",)})
        # the policy's two conclusions hold: no violations derived
        self.assertEqual(engine.rels.get("conclusion1_violated", set()), set())
        self.assertEqual(engine.rels.get("conclusion2_violated", set()), set())


class ClosedAndOpenWorldTests(unittest.TestCase):
    """Lesson 4: the two engines disagree about what absence means, and
    the disagreement is observable."""

    def test_missing_data_produces_a_confident_wrong_answer(self):
        engine = run_program(load("missing-data.dl"))
        # dana has no employment record at all
        self.assertIn(("dana",), engine.rels["eligible_naive"])
        self.assertNotIn(("dana",), engine.rels["eligible"])
        self.assertEqual(engine.rels["pending"], {("dana",)})
        self.assertEqual(engine.rels["eligible"], {("bob",)})
        # and the wrong answer comes with a full derivation
        tree = "\n".join(explain(engine, "eligible_naive", ("dana",)))
        self.assertIn("not employed(dana)", tree)

    def test_closed_world_is_non_monotone(self):
        base = load("tweety.dl")
        self.assertEqual(run_program(base).rels["flies"], {("tweety",)})
        # adding a fact REMOVES a conclusion
        self.assertEqual(
            run_program(base + "\npenguin(tweety).").rels.get("flies", set()),
            set())

    def test_open_world_is_monotone(self):
        base = load("family-ontology.dl")
        before = subsumption.load(base).classify()["father"]
        after = subsumption.load(base + "\nisa(father, taxpayer).\n"
                                 ).classify()["father"]
        # adding an axiom only ever ADDS subsumers
        self.assertTrue(before < after)
        self.assertIn("taxpayer", after - before)


class DefeasibleTests(unittest.TestCase):
    """Defeasible logic (lesson 18): the proof conditions of Antoniou,
    Billington, Governatori & Maher (2001), ambiguity propagation after
    Maher (2012), and the course's own example theories."""

    @staticmethod
    def tags(text, lit=("p", ()), policy="blocking"):
        t = defeasible.Theory.parse(text).conclusions(policy)
        return {tag for tag in ("+Δ", "−Δ", "+∂", "−∂") if lit in t[tag]}

    @staticmethod
    def conclusions(name, policy="blocking"):
        return defeasible.Theory.parse(load(name)).conclusions(policy)

    def test_the_papers_six_outcome_classes(self):
        # TOCL 2001, section 3: one theory per possible outcome for p
        self.assertEqual(self.tags("p -> p."), set())                  # A
        self.assertEqual(self.tags("=> p.  p -> p."), {"+∂"})          # B
        self.assertEqual(self.tags("-> p."), {"+Δ", "+∂"})             # C
        self.assertEqual(self.tags("=> p."), {"−Δ", "+∂"})             # D
        self.assertEqual(self.tags("p => p."), {"−Δ"})                 # E
        self.assertEqual(self.tags("p => r."), {"−Δ", "−∂"})           # F

    def test_birds_superiority_and_the_defeater(self):
        t = self.conclusions("birds.dfl")
        self.assertIn(("flies", ("tweety",)), t["+∂"])
        self.assertIn(("~flies", ("opus",)), t["+∂"])
        # the defeater blocks flies(freddie) and proves nothing itself
        self.assertIn(("flies", ("freddie",)), t["−∂"])
        self.assertIn(("~flies", ("freddie",)), t["−∂"])

    def test_a_missing_priority_shows_as_a_conflict(self):
        draft = self.conclusions("lending-defeasible-draft.dfl")
        fixed = self.conclusions("lending-defeasible.dfl")
        jon, njon = ("may_borrow", ("jon",)), ("~may_borrow", ("jon",))
        self.assertTrue({jon, njon} <= draft["−∂"])     # −∂ both ways
        self.assertIn(njon, fixed["+∂"])                # r2 > r1 settles it
        for t in (draft, fixed):
            self.assertEqual(
                sorted(a[0] for p, a in t["+∂"] if p == "may_borrow"),
                ["iris", "lena"])
            self.assertIn(("~may_borrow", ("kim",)), t["+∂"])

    def test_team_defeat(self):
        team = ("a. b. c. d.  t1: a => p.  t2: b => p.  s1: c => ~p.  "
                "s2: d => ~p.  t1 > s1.  t2 > s2.")
        # each attacker is beaten, by a different member of the team
        self.assertEqual(self.tags(team), {"−Δ", "+∂"})
        self.assertIn("−∂", self.tags(team.replace("t2 > s2.", "")))

    def test_ambiguity_blocking_and_propagating(self):
        # Maher 2012's example: blocking contains the ambiguity about p;
        # propagation lets it reach q through r4
        blocking = self.conclusions("ambiguity.dfl")
        propagating = self.conclusions("ambiguity.dfl", "propagating")
        self.assertIn(("q", ()), blocking["+∂"])
        self.assertIn(("q", ()), propagating["−∂"])
        for t in (blocking, propagating):
            self.assertTrue({("p", ()), ("~p", ()), ("~q", ())} <= t["−∂"])

    def test_loops_stay_undecided(self):
        t = self.conclusions("loops.dfl")
        self.assertEqual(t["undecided"],
                         {("a", ()), ("b", ()), ("p", ()), ("q", ())})
        self.assertEqual(t["−∂"], {("~p", ())})
        # with variables, a loop nothing starts is never instantiated
        t = defeasible.Theory.parse("a(X) => b(X). b(X) => a(X).").conclusions()
        self.assertEqual(set().union(*t.values()), set())

    def test_a_missing_premise_refutes(self):
        t = defeasible.Theory.parse("p. r1: p, q => r.").conclusions()
        self.assertIn(("r", ()), t["−∂"])
        self.assertIn(("q", ()), t["−∂"])

    def test_exercise_answers(self):
        with open(os.path.join(HERE, "exercises", "18-answers.dfl")) as fh:
            text = fh.read()
        theory = defeasible.Theory.parse(text)
        t = theory.conclusions()
        self.assertEqual(
            sorted(a[0] for p, a in t["+∂"] if p == "may_borrow"),
            ["iris", "lena", "mo"])
        self.assertIn(("hawk", ("nixon",)), t["+∂"])
        self.assertIn(("hawk", ("nixon",)),
                      theory.conclusions("propagating")["−∂"])

    def test_malformed_theories_are_refused(self):
        for text, says in (
                ("r1: => p. r2: => ~p. r1 > r2. r2 > r1.", "cyclic"),
                ("r1: => p. r1 > r9.", "unknown rule r9"),
                ("p(a). ~p(a, b).", "arities"),
                ("r1: p(a).", "must be a rule"),
                ("a => b => c.", "one arrow"),
                ("=> p", "end of input"),
                ("r1: => p. r1: => q.", "used twice"),
                ("p(X) => q(Y).", "head variable Y")):
            with self.subTest(text=text):
                with self.assertRaises(DatalogError) as cm:
                    defeasible.Theory.parse(text).conclusions()
                self.assertIn(says, str(cm.exception))
        with self.assertRaises(DatalogError):
            defeasible.Theory.parse("=> p.").conclusions("sideways")

    def random_theory(self, rng):
        atoms = ["p", "q", "r", "s", "t"]
        lit = lambda: ("~" if rng.random() < 0.4 else "") + rng.choice(atoms)
        lines = [lit() + "." for _ in range(rng.randint(0, 2))]
        labels = []
        for i in range(rng.randint(1, 7)):
            body = ", ".join(lit() for _ in range(rng.randint(0, 2)))
            arrow = rng.choice(["->", "=>", "=>", "~>"])
            labels.append("r%d" % i)
            lines.append("r%d: %s %s %s." % (i, body, arrow, lit()))
        for _ in range(rng.randint(0, 3)):     # acyclic: higher beats lower
            a, b = sorted(rng.sample(range(len(labels)), 2)) if len(
                labels) > 1 else (0, 0)
            if a != b:
                lines.append("r%d > r%d." % (b, a))
        return "\n".join(lines)

    def test_proof_theory_invariants_on_random_theories(self):
        # the relations TOCL 2001 proves between the four tags, and
        # consistency: q and ~q both +∂ only when both are +Δ
        rng = random.Random(18)
        for _ in range(400):
            text = self.random_theory(rng)
            for policy in ("blocking", "propagating"):
                with self.subTest(theory=text, policy=policy):
                    t = defeasible.Theory.parse(text).conclusions(policy)
                    self.assertLessEqual(t["+Δ"], t["+∂"])
                    self.assertLessEqual(t["−∂"], t["−Δ"])
                    self.assertFalse(t["+Δ"] & t["−Δ"])
                    self.assertFalse(t["+∂"] & t["−∂"])
                    for q in t["+∂"]:
                        nq = defeasible.complement(q)
                        if nq in t["+∂"]:
                            self.assertTrue({q, nq} <= t["+Δ"])

    def test_an_unsupported_attacker_blocks_under_neither_policy(self):
        # b has no rule, so r2 is not even supported (−σ): q is proved
        # under propagation too, without any superiority to beat r2
        theory = defeasible.Theory.parse("a. r1: a => q. r2: b => ~q.")
        for policy in ("blocking", "propagating"):
            with self.subTest(policy=policy):
                c = theory.conclusions(policy)
                self.assertIn(("q", ()), c["+∂"])
                self.assertIn(("~q", ()), c["−∂"])

    def test_conclusions_do_not_depend_on_the_order_literals_are_visited(self):
        # the fixpoints sweep literals in set order, which renaming
        # them changes; a sweep that stopped a pass early would answer
        # differently under some names
        rng = random.Random(2012)
        names = ["alpha", "bravo", "delta", "echo", "golf", "hotel",
                 "kilo", "lima", "mike", "oscar"]
        for _ in range(300):
            text = self.random_theory(rng)
            for policy in ("blocking", "propagating"):
                expected = defeasible.Theory.parse(text).conclusions(policy)
                for _ in range(3):
                    alias = dict(zip("pqrst", rng.sample(names, 5)))
                    back = {v: k for k, v in alias.items()}
                    renamed = re.sub(r"\b[pqrst]\b",
                                     lambda m: alias[m.group()], text)
                    got = defeasible.Theory.parse(renamed).conclusions(policy)
                    with self.subTest(theory=text, policy=policy,
                                      renamed=renamed):
                        self.assertEqual(
                            {tag: {(("~" if n.startswith("~") else "")
                                    + back[n.lstrip("~")], a)
                                   for n, a in lits}
                             for tag, lits in got.items()}, expected)

    def test_strict_theories_are_datalog(self):
        # with strict rules only, +Δ is the least model the core engine
        # computes for the same rules read as Datalog
        rng = random.Random(1994)
        for _ in range(200):
            edges = {(rng.choice("abcd"), rng.choice("abcd"))
                     for _ in range(rng.randint(1, 6))}
            facts = " ".join("e(%s, %s)." % e for e in sorted(edges))
            rules = ("p(X, Y) :- e(X, Y).  p(X, Z) :- p(X, Y), e(Y, Z).  "
                     "q(X) :- p(X, X).")
            dfl = (facts + " e(X, Y) -> p(X, Y).  p(X, Y), e(Y, Z) -> "
                   "p(X, Z).  p(X, X) -> q(X).")
            want = run_program(facts + rules).rels
            got = defeasible.Theory.parse(dfl).conclusions()["+Δ"]
            for pred in ("p", "q"):
                self.assertEqual({a for p, a in got if p == pred},
                                 set(want.get(pred, ())), dfl)

    def test_grounding_joins_only_the_smallest_binding_subsets(self):
        # every subset that binds the variables, larger ones included,
        # finds the same instances; checked on random rules
        from itertools import combinations
        rng = random.Random(18)
        for i in range(60):
            facts = " ".join("%s(%s, %s)." % (rng.choice("pqr"),
                                              rng.choice("abc"),
                                              rng.choice("abc"))
                             for _ in range(6))
            body = ["%s(%s, %s)" % (rng.choice("pqr"), rng.choice("XYZa"),
                                    rng.choice("XYZ")) for _ in range(4)]
            var = next(v for v in "XYZ" if v in "".join(body))
            theory = defeasible.Theory.parse(
                "%s r: %s => h(%s)." % (facts, ", ".join(body), var))
            _label, _kind, head, atoms = theory.rules[0]
            engine = Engine(Program([Rule(a, ()) for a in theory.facts]))
            engine.run()
            every = {tuple((a.pred, engine.instantiate(a, s)) for a in atoms)
                     for n in range(len(atoms) + 1)
                     for part in combinations(atoms, n)
                     if defeasible._variables(part)
                     == defeasible._variables(atoms)
                     for s in engine.substitutions(
                         Rule(head, tuple(map(Literal, part))))}
            with self.subTest(iteration=i, body=body):
                self.assertEqual({g[3] for g in theory.ground()[1]}, every)
        # 2**16 joins before; now one per literal that binds X alone
        wide = defeasible.Theory.parse("p0(a). r: %s => h(X)." % ", ".join(
            "p%d(X)" % i for i in range(16)))
        calls, join = [], Engine.substitutions
        Engine.substitutions = lambda self, rule, *a, **k: (
            calls.append(rule), join(self, rule, *a, **k))[1]
        try:
            wide.ground()
        finally:
            Engine.substitutions = join
        self.assertLess(len(calls), 40)


class StableModelSearchTests(unittest.TestCase):
    """Stable models by SAT (lesson 5): the solver proposes, the
    Gelfond-Lifschitz check disposes, and the exhaustive search is the
    definition both must agree with."""

    @staticmethod
    def key(models):
        return sorted(sorted(map(repr, m)) for m in models)

    def test_agrees_with_exhaustive_search_on_random_programs(self):
        rng = random.Random(11)
        found = unfounded = 0
        for _ in range(1500):
            k = rng.randint(2, 7)
            atoms = ["a%d" % i for i in range(k)]
            rules = []
            for _r in range(rng.randint(1, 10)):
                body = [("not " if rng.random() < .45 else "") + a
                        for a in rng.sample(atoms, rng.randint(0, min(3, k)))]
                head = rng.choice(atoms)
                rules.append("%s :- %s." % (head, ", ".join(body))
                             if body else "%s." % head)
            clauses = parse(" ".join(rules))
            log = []
            sat = stable_models(clauses, log=log)
            self.assertEqual(self.key(sat),
                             self.key(stable_models(clauses, exhaustive=True)),
                             " ".join(rules))
            self.assertEqual(sum(k == "stable" for k, _a in log), len(sat))
            found += len(sat)
            unfounded += sum(k == "unfounded" for k, _a in log)
        # the sample must exercise both outcomes of the check
        self.assertGreater(found, 500)
        self.assertGreater(unfounded, 20)

    def test_agrees_on_the_shipped_programs(self):
        for name in ("barber", "win", "eligibility-choice",
                     "eligibility-paradox", "eligibility-stable",
                     "cafe-paradox", "cafe-foodary", "tweety", "even-odd",
                     "vouching"):
            with self.subTest(program=name):
                clauses = parse(load(name + ".dl"))
                self.assertEqual(
                    self.key(stable_models(clauses)),
                    self.key(stable_models(clauses, exhaustive=True)))

    def test_a_circular_argument_is_proposed_and_refused(self):
        log = []
        models = stable_models(parse(load("vouching.dl")), log=log)
        self.assertEqual(log[0], ("unfounded", {("trusted", ("ann",)),
                                                ("trusted", ("bob",))}))
        self.assertEqual([k for k, _a in log], ["unfounded", "stable"])
        derived = {a for a in models[0] if a[0] in ("active", "revoked",
                                                    "trusted", "breach")}
        self.assertEqual(derived, {("active", ("ann",)),
                                   ("trusted", ("ann",)),
                                   ("trusted", ("bob",))})
        # require trust with no invitation at all, and nothing is left
        log = []
        self.assertEqual(stable_models(parse(
            "person(ann). person(bob). vouches(ann, bob). vouches(bob, ann). "
            "maybe(ann). in(P) :- maybe(P), not out(P). "
            "out(P) :- maybe(P), not in(P). "
            "trusted(P) :- in(P), out(P). "
            "trusted(P) :- vouches(Q, P), trusted(Q). "
            "breach :- person(P), not trusted(P), not breach."), log=log), [])

    def test_more_atoms_than_exhaustive_search_could_try(self):
        clauses = parse(load("colouring.dl"))
        log = []
        models = stable_models(clauses, log=log)
        self.assertEqual(len(models), 6)
        self.assertEqual([k for k, _a in log], ["stable"] * 6)
        for m in models:
            paint = dict(t for p, t in m if p == "painted")
            self.assertEqual(len(paint), 4)
            for p, (r, s) in ((p, t) for p, t in m if p == "border"):
                self.assertNotEqual(paint[r], paint[s])
            self.assertNotIn(("clash", ()), m)
        with self.assertRaisesRegex(DatalogError, "grounds to 25"):
            stable_models(clauses, exhaustive=True)

    def test_completion_simplifies_what_is_already_settled(self):
        from tiny_datalog.semantics import _completion, ground_program
        facts, rules, cands = ground_program(parse(
            "f(a). p(X) :- f(X), not q(X). q(X) :- f(X), not p(X). "
            "r(X) :- f(X), not f(X). s(X) :- f(X), not z(X)."))
        atoms = sorted(cands)
        number = {a: i + 1 for i, a in enumerate(atoms)}
        cnf, bodies = _completion(facts, rules, number)
        # r's rule negates a fact and is dropped, so r(a) has no support;
        # s's rule negates an atom nothing derives and has an empty body
        self.assertIn([-number[("r", ("a",))]], cnf)
        self.assertEqual(len(bodies), 3)
        from tiny_datalog.sat import solve
        s_body = [b for h, _p, b in bodies if h == ("s", ("a",))][0]
        self.assertIn([s_body], cnf)
        self.assertIn(number[("s", ("a",))], solve(cnf))

    def test_cli_trace_and_query_filter(self):
        cli = run_cli
        r = cli("datalog.py", "--models", "--trace", "programs/vouching.dl")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("Search: 5 candidate atoms, 2 candidate models "
                      "proposed\n  1: refused: only each other to support "
                      "trusted(ann), trusted(bob)\n  2: stable\n", r.stdout)
        r = cli("datalog.py", "--models", "-q", "painted(wa, C)",
                "programs/colouring.dl")
        self.assertIn("Stable models: 6\n  model 1: painted(wa, green).\n",
                      r.stdout)
        self.assertIn("  true:      (nothing asked for)\n", r.stdout)
        self.assertNotIn("other(", r.stdout)
        # a query may ask about a stated fact, in every model
        r = cli("datalog.py", "--models", "-q", "border(wa, X)",
                "programs/colouring.dl")
        self.assertIn("  model 1: border(wa, nt).  border(wa, sa).\n",
                      r.stdout)
        # a bad query is refused before any work is reported
        r = cli("datalog.py", "--models", "-q", "painted(wa)",
                "programs/colouring.dl")
        self.assertEqual(r.returncode, 1)
        self.assertIn("arity", r.stderr)
        self.assertEqual(r.stdout, "")
