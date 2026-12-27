"""
indexes.py — the fewest indexes that serve every lookup.  (Lesson 29)

An index is the relation sorted by some order of its columns, and an
order serves every lookup by a leading part of it: sorted by (c2, c3,
c1), a table can be searched by c2, by c2 and c3, or by all three.  So
one index can stand for several, when the sets of columns looked up by
are nested:

    {c2}  within  {c2, c3}  within  {c1, c2, c3}      one order: c2, c3, c1

Such a nest is a *chain*, and the question becomes how few chains cover
all the sets.  By Dilworth's theorem that number is the size of the
largest group of sets none of which contains another, and it is found by
matching: give every set at most one next set, larger, and used by
nobody else.  Each successful match joins two chains into one, so the
most matches leave the fewest chains.  Souffle chooses its indexes this
way (Subotic and others, 2018).
"""

from __future__ import annotations


def fewest_orders(searches, width):
    """The fewest column orders such that each search (a set of column
    positions) is a leading part of one of them, or of 0, 1, ...,
    width - 1, the order the table itself is stored in."""
    stored = [frozenset(range(n)) for n in range(width + 1)]
    sets = sorted({frozenset(s) for s in searches} - set(stored),
                  key=lambda s: (len(s), sorted(s)))
    after, before = {}, {}          # the matching, read both ways

    def match(s, refused):
        """Find s a next set, moving others along if that frees one."""
        for t in sets:
            if s < t and t not in refused:
                refused.add(t)
                if t not in before or match(before[t], refused):
                    after[s], before[t] = t, s
                    return True
        return False

    for s in sets:
        match(s, set())
    orders = []
    for s in sets:
        if s not in before:         # the smallest of its chain
            order = sorted(s)
            while s in after:
                order += sorted(after[s] - s)
                s = after[s]
            orders.append(tuple(order))
    return orders
