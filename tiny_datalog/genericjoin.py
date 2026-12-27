"""
genericjoin.py — joining one variable at a time.  (Lesson 29)

Every other bottom-up engine here, SQLite included, joins one *relation*
at a time: solve the first literal, extend each solution by the second,
and so on.  For

    triangle(X, Y, Z) :- edge(X, Y), edge(Y, Z), edge(Z, X).

that means building every path of two edges before asking which of them
close, and one vertex with many neighbours is enough to make the paths
number N * N when the triangles cannot exceed N * sqrt(N).  Reordering
does not help: every pair of these literals has the same problem.

This engine takes one *variable* at a time.  Pick a value for X that all
the literals mentioning X agree on, then one for Y, given that X, then
one for Z.  A value is only ever tried if every literal could still
match, and the candidates are always read from whichever literal has
the fewest.  That last rule is the whole trick: it is Generic Join (Ngo,
Re and Rudra, 2013), and it is *worst-case optimal*, never doing much
more work than the largest answer relations of those sizes could have.

The data structure is a trie: nested dicts, one level per variable.
For edge(X, Y) with X chosen first,

    {"a": {"b": {}, "c": {}},  "b": {"c": {}}}

lists the X values at the top and, under each, the Y values that go with
it.  A constant is a level whose key is already known.

Only the join changes.  GenericJoinEngine is datalog.py's Engine with
`substitutions` replaced, so the rounds, the deltas, aggregation,
negation and explanations are inherited.  It is engine "generic" in
engines.py, and gives the answers the others give.
"""

from __future__ import annotations

from collections import defaultdict

from tiny_datalog.core import Const, body_order, is_comparison
from tiny_datalog.datalog import Engine


def insert(trie, levels, tup):
    """Add a tuple to a trie.  Each level is a tuple of argument
    positions that hold one variable: ((0,), (1,)) for edge(X, Y), and
    ((0, 1),) for edge(X, X), where a tuple that disagrees with itself
    has no place."""
    for level in levels:
        if len(level) > 1 and any(tup[i] != tup[level[0]] for i in level):
            return
    for level in levels:
        trie = trie.setdefault(tup[level[0]], {})


def variable_order(atoms, bound, first=None):
    """The order to choose variables in.  Any order is worst-case
    optimal; this one is a guess at a cheap one.  Begin with the atom
    `first` (the delta, usually the smallest), go on with a variable
    that shares an atom with one already chosen, and among those prefer
    the one the most atoms can veto."""
    names = [{a.name for a in atom.args if not isinstance(a, Const)}
             for atom in atoms]
    left = [n for n in dict.fromkeys(
        a.name for atom in atoms for a in atom.args
        if not isinstance(a, Const)) if n not in bound]
    # an atom with something known in it already is a place to start
    begun = [any(isinstance(a, Const) or a.name in bound for a in atom.args)
             for atom in atoms]
    order = []
    while left:
        def score(v):
            at = [i for i, ns in enumerate(names) if v in ns]
            return (first in at, any(begun[i] for i in at), len(at))
        best = max(left, key=score)         # the earliest, on a tie
        left.remove(best)
        order.append(best)
        begun = [b or best in ns for b, ns in zip(begun, names)]
    return order


class GenericJoinEngine(Engine):
    """Semi-naive evaluation with Generic Join inside each rule."""

    def __init__(self, program, naive=False):
        super().__init__(program, naive)
        self._tries = {}        # (pred, levels) -> trie of that relation
        self.tried = 0          # candidate values looked at, in all

    def _absorb(self, delta, stat):
        # relations only grow, so a trie is kept up to date, not rebuilt
        for (pred, levels), trie in self._tries.items():
            for tup in delta.get(pred, ()):
                insert(trie, levels, tup)
        super()._absorb(delta, stat)

    def _trie(self, pred, levels, delta=None):
        """The relation (or, given a delta, what is new in it) as a trie."""
        if delta is None and (pred, levels) in self._tries:
            return self._tries[pred, levels]
        trie = {}
        source = self.rels if delta is None else delta
        for tup in source.get(pred, ()):
            insert(trie, levels, tup)
        if delta is None:
            self._tries[pred, levels] = trie
        return trie

    def eval_rule(self, rule, delta_occ=None, delta=None):
        """As Engine.eval_rule, but without enumerating what cannot
        matter: values of a variable only one literal mentions."""
        wanted = {a.name for a in rule.head.args if not isinstance(a, Const)}
        for s in self.substitutions(rule, delta_occ, delta, wanted=wanted):
            yield self.instantiate(rule.head, s)

    def substitutions(self, rule, delta_occ=None, delta=None, seed=None,
                      wanted=None):
        """Every substitution satisfying the body, as Engine gives them.
        With `wanted`, a set of variables, those that are neither wanted
        nor needed to decide the body may be left unbound."""
        seed = dict(seed) if seed else {}
        joined, filters = [], []
        for i in body_order(rule.body):
            lit = rule.body[i]
            (filters if lit.negated or is_comparison(lit)
             else joined).append(i)
        atoms = [rule.body[i].atom for i in joined]
        order = variable_order(atoms, seed, joined.index(delta_occ)
                               if delta_occ is not None else None)
        idle = []
        if wanted is not None:
            uses = defaultdict(int)
            for lit in rule.body:
                for name in {a.name for a in lit.atom.args
                             if not isinstance(a, Const)}:
                    uses[name] += 1
            idle = [v for v in order if uses[v] == 1 and v not in wanted]
        # last in every trie, so that not going down to them is enough:
        # reaching the node above already shows there is a value
        order = [v for v in order if v not in idle] + idle

        nodes = []                  # where each atom's trie has got to
        at = {v: [] for v in order}     # variable -> the atoms it is in
        for i, atom in zip(joined, atoms):
            changed = delta if i == delta_occ else None
            if not atom.args and not (
                    self.rels if changed is None else changed
                    ).get(atom.pred):
                return []
            known, where = [], defaultdict(list)
            for pos, a in enumerate(atom.args):
                if isinstance(a, Const) or a.name in seed:
                    known.append((pos, a.value if isinstance(a, Const)
                                  else seed[a.name]))
                else:
                    where[a.name].append(pos)
            mine = [v for v in order if v in where]
            node = self._trie(atom.pred, tuple(
                [(pos,) for pos, _ in known]
                + [tuple(where[v]) for v in mine]), changed)
            for _pos, value in known:
                node = node.get(value)
                if node is None:
                    return []
            if mine and not node:
                return []           # an empty relation
            for v in mine:
                at[v].append(len(nodes))
            nodes.append(node)

        found = []
        self._extend(order[:len(order) - len(idle)], 0, at, nodes, seed,
                     found)
        for i in filters:
            lit = rule.body[i]
            found = self._join_step(lit, found,
                                    self.rels.get(lit.atom.pred, ()))
        return found

    def _extend(self, order, depth, at, nodes, subst, found):
        """Choose a value for order[depth], then for the rest."""
        if depth == len(order):
            found.append(dict(subst))
            return
        var = order[depth]
        here = [nodes[k] for k in at[var]]
        fewest = min(here, key=len)
        self.tried += len(fewest)
        for value in fewest:
            below = [node.get(value) for node in here]
            if None in below:
                continue            # some literal has nothing for it
            for k, node in zip(at[var], below):
                nodes[k] = node
            subst[var] = value
            self._extend(order, depth + 1, at, nodes, subst, found)
        subst.pop(var, None)
        for k, node in zip(at[var], here):
            nodes[k] = node
