"""The two tables of lesson 30: what a repair takes out, beside
delete-and-rederive, and what it costs, beside evaluating again.

    python3 benchmarks/repair.py        # a few seconds
"""

import os
import random
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(__file__), os.pardir))

from tiny_datalog.database import Database              # noqa: E402
from tiny_datalog.database.repair import Repair         # noqa: E402
from tiny_datalog.incremental import IncrementalEngine  # noqa: E402

PATHS = """path(X, Y) :- edge(X, Y).
path(X, Z) :- path(X, Y), edge(Y, Z).
"""
SUPPLY = """uses(S, P) :- runs(S, P).
uses(S, Q) :- uses(S, P), depends(P, Q).
exposed(S, A) :- uses(S, P), advisory(A, P).
bad(S) :- exposed(S, A), not accepted(S, A).
clear(S) :- runs(S, _), not bad(S).
issues(S, count(A)) :- exposed(S, A).
"""


class Counting(Repair):
    """Repair, adding up what the first phase takes out."""
    out = 0

    def _withdraw_from(self, *args):
        n = super()._withdraw_from(*args)
        Counting.out += n
        return n


def timed(db):
    t0 = time.perf_counter()
    db.refresh()
    return (time.perf_counter() - t0) * 1000


def taken_out(name, edges, rng):
    """Means over ten single deletions: DRed's, ours, what really went."""
    edges = sorted(edges)
    text = PATHS + "".join("edge(%s, %s).\n" % e for e in edges)
    db = Database(rules=PATHS)
    db.add({"edge": edges})
    db.refresh()
    dred = went = Counting.out = 0
    for e in rng.sample(edges, 10):
        stats = IncrementalEngine(text).delete("edge(%s, %s)." % e)
        dred += stats["over_deleted"] - 1       # not the edge itself
        went += stats["net_removed"] - 1
        db.retract({"edge": [e]})
        db.refresh()
        db.add({"edge": [e]})
        kept, Counting.out = Counting.out, 0    # an insertion takes none
        db.refresh()
        Counting.out += kept
    print("| %s | %s | %.0f | %.0f | %.0f |" % (
        name, format(len(db.relation("path")), ","), dred / 10,
        Counting.out / 10, went / 10))


def costs(name, rules, facts, changes):
    """Milliseconds for each change, and for everything from nothing."""
    db = Database(rules=rules)
    db.add(facts)
    db.refresh()
    db.add({"warm_up": ["x"]})      # the first repair makes its indexes
    pred = next(iter(facts))
    db.retract({pred: [facts[pred][0]]})
    db.refresh()
    db.add({pred: [facts[pred][0]]})
    db.refresh()
    for label, script in changes:
        db.apply(script)
        repair = timed(db)
        touched = sum(s["new"] + s["gone"] + s["back"]
                      for s in db.evaluation.stats)
        # the same facts, from nothing, in a store of its own
        fresh = Database(rules=rules)
        fresh.add({p: db.relation(p) for p in facts})
        print("| %s: %s | %s | %.1f | %.0f |" % (
            name, label, format(touched, ","), repair, timed(fresh)))


def main():
    rng = random.Random(30)
    import tiny_datalog.database.store as store
    store.Repair = Counting
    print("| Graph | `path` facts | DRed takes out | A repair takes out "
          "| Really gone |\n|---|---|---|---|---|")
    node = lambda n: "n%d" % rng.randrange(n)
    taken_out("60 nodes, 150 random edges",
              {(node(60), node(60)) for _ in range(150)}, rng)
    taken_out("grid, 8 by 8", {
        ("g%d_%d" % (i, j), "g%d_%d" % (i + a, j + b)) for i in range(8)
        for j in range(8) for a, b in ((0, 1), (1, 0))
        if i + a < 8 and j + b < 8}, rng)
    taken_out("chain of 60",
              {("n%d" % i, "n%d" % (i + 1)) for i in range(60)}, rng)

    n = 4000
    depends = sorted({("p%d" % i, "p%d" % rng.randrange(
        i + 1, min(n, i + 200))) for i in range(n - 1) for _ in range(3)})
    runs = [("s%d" % i, "p%d" % rng.randrange(n)) for i in range(200)]
    advisory = [("a%d" % i, "p%d" % rng.randrange(n)) for i in range(80)]
    print("\n| Change | Answers touched | Repair, ms | From nothing, ms |\n"
          "|---|---|---|---|")
    costs("supply chain", SUPPLY, {
        "depends": depends, "runs": runs, "advisory": advisory}, [
        ("a dependency removed", "depends(%s, %s)~." % depends[n]),
        ("a service added", "runs(new, %s)." % runs[3][1]),
        ("a service removed", "runs(%s, %s)~." % runs[3]),
        ("an advisory withdrawn", "advisory(%s, %s)~." % advisory[2]),
        ("a risk accepted", "accepted(s1, a1).")])
    costs("chain of 400", PATHS, {
        "edge": [("v%d" % i, "v%d" % (i + 1)) for i in range(400)]}, [
        ("one more edge", "edge(v400, v401)."),
        ("cut in the middle", "edge(v200, v201)~.")])


if __name__ == "__main__":
    main()
