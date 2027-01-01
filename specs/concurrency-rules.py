"""Tests the waiting rules of concurrency.md on random small programs.

It generates goroutines that only take steps that the rules allow, then runs
them in every possible order and looks for a state where nobody can go on. This
is a search for mistakes in the rules, not a proof. Covered: locks, wait groups,
channels with and without a buffer, close, range, and messages that carry debts.
Not covered: endless loops, RWMutex, select, and starting goroutines later on.

    python3 concurrency-rules.py [--seconds 40] [--seed 1] [--debts] [--without RULE]

--debts makes one channel carry a debt in each message. --without switches a rule
off: `order`, `ends` (the exemption covers both ends of a channel) or `carried`
(debts in messages have no place). This has to produce deadlocks.
"""

import argparse
import random
import time
from collections import Counter


class Goroutine:
    def __init__(self):
        self.room = Counter()  # sends that it may do
        self.coming = Counter()  # receives that it may do
        self.owes = Counter()
        self.open = set()  # closable channels that it may still send on
        self.ops = []


class Rules:
    def __init__(self, rng, debts, without):
        self.rng, self.debts, self.without = rng, debts, without

    def objects(self):
        """Random objects, a random order, and the credits and debts at the start."""
        rng = self.rng
        locks, channels, goroutines = rng.randint(0, 2), rng.randint(1, 3), rng.randint(2, 4)
        if self.debts:
            locks, channels, goroutines = rng.randint(0, 1), 2, rng.randint(2, 3)
        self.locks = [("lock", i) for i in range(locks)]
        self.channels = [("channel", i) for i in range(channels)]
        self.groups = [("group", i) for i in range(rng.randint(int(self.debts), 2))]
        self.capacity = {c: rng.choice([0, 0, 1, 2]) for c in self.channels}
        self.closer = {}  # a closable channel and the group of its senders
        self.carries = {}  # the debt in each message of a channel
        if self.debts:
            c, d = self.channels
            self.carries[c] = ("sends", d) if rng.random() < 0.5 else ("done", rng.choice(self.groups))
        else:
            for c in self.channels:
                if rng.random() < 0.3:
                    self.closer[c] = ("group", "senders of %d" % c[1])
                    self.groups.append(self.closer[c])
        places = self.locks + self.groups
        places += [(c, end) for c in self.channels for end in ("receive", "send")]
        rng.shuffle(places)
        self.place = {p: i for i, p in enumerate(places)}

        team = [Goroutine() for _ in range(goroutines)]
        some = lambda: rng.choice(team)
        for c in self.channels:
            if c in self.closer:
                some().owes["close", c] += 1
                for g in rng.sample(team, rng.randint(1, 2)):
                    g.owes["drains", c] += 1
                for g in rng.sample(team, rng.randint(1, 2)):
                    g.owes["done", self.closer[c]] += 1
                    g.open.add(c)
                continue
            if c not in self.carries:
                for _ in range(self.capacity[c]):
                    some().room[c] += 1
            if self.debts and rng.random() < 0.8:  # one goroutine sends, one receives
                for _ in range(rng.randint(int(c in self.carries), 2)):
                    sender, receiver = rng.sample(team, 2)
                    sender.room[c] += 1
                    sender.owes["sends", c] += 1
                    receiver.coming[c] += 1
                    receiver.owes["receives", c] += 1
                continue
            for _ in range(rng.randint(int(c in self.carries), 2)):
                some().room[c] += 1
                some().owes["receives", c] += 1
            for _ in range(rng.randint(0, 2)):
                some().coming[c] += 1
                some().owes["sends", c] += 1
        for w in self.groups:
            if w not in self.closer.values():
                for _ in range(rng.randint(0, 2)):
                    some().owes["done", w] += 1
        self.pending = Counter()
        for g in team:
            for (kind, x), n in g.owes.items():
                if kind == "done":
                    self.pending[x] += n
        return team

    def places(self, debt):
        kind, x = debt
        if kind in ("unlock", "done"):
            return [self.place[x]]
        if kind in ("sends", "close"):
            return [self.place[x, "receive"]]
        here = [self.place[x, "send"]]  # receives, drains
        if x in self.carries and self.without != "carried":
            here += self.places(self.carries[x])
        return here

    def may_wait(self, g, x, end=None):
        """The order rule: everything owed lies before the place to wait at."""
        if self.without == "order":
            return True
        at = self.place[(x, end) if end else x]
        for (kind, y), n in g.owes.items():
            if not n:
                continue
            if y == x and end == "receive" and kind in ("receives", "drains"):
                continue
            if y == x and end == "send" and kind in ("sends", "close"):
                continue
            if y == x and end and self.without == "ends":
                continue
            if any(p >= at for p in self.places((kind, y))):
                return False
        return True

    def steps(self, g, inside=False):
        """The steps that the rules allow now, or in the body of a range loop."""
        out = []
        for m in self.locks:
            if g.owes["unlock", m]:
                out.append(("unlock", m))
            elif self.may_wait(g, m):
                out.append(("lock", m))
        for c in self.channels:
            if c in self.closer:
                if c in g.open and self.may_wait(g, c, "send"):
                    out.append(("send", c))
                if inside:
                    continue
                if g.owes["close", c] and c not in g.open and self.may_wait(g, self.closer[c]):
                    out.append(("close", c))
                if g.owes["drains", c] and self.may_wait(g, c, "receive"):
                    out.append(("range", c))
            elif not inside:
                kind, x = self.carries.get(c, ("", None))
                if g.room[c] and self.may_wait(g, c, "send") and (kind != "done" or g.owes[kind, x]):
                    out.append(("send", c))
                if g.coming[c] and self.may_wait(g, c, "receive") and (not kind or g.owes["receives", c]):
                    out.append(("receive", c))
        for w in self.groups:
            if inside:
                break
            if g.owes["done", w]:
                out.append(("done", w))
            if self.may_wait(g, w) and not (self.debts and self.rng.random() < 0.7):
                out.append(("wait", w))
        return out

    def take(self, g, step):
        kind, x = step
        carried = self.carries.get(x)
        if kind == "lock":
            g.owes["unlock", x] += 1
        elif kind == "unlock":
            g.owes["unlock", x] -= 1
        elif kind == "done":
            g.owes["done", x] -= 1
            if not g.owes["done", x]:
                g.open -= {c for c, w in self.closer.items() if w == x}
        elif kind == "close":
            g.owes["close", x] -= 1
        elif kind == "send" and x not in self.closer:
            g.room[x] -= 1
            if g.owes["sends", x]:
                g.owes["sends", x] -= 1
            else:
                g.coming[x] += 1
            if carried and carried[0] == "sends":
                g.coming[carried[1]] += 1  # the promise is made with the message
            elif carried:
                g.owes[carried] -= 1
        elif kind == "receive":
            g.coming[x] -= 1
            if g.owes["receives", x]:
                g.owes["receives", x] -= 1
            else:
                g.room[x] += 1
            if carried:
                g.owes[carried] += 1

    def body(self, g):
        """A loop body that leaves the debts as they were, or None."""
        before, out = +g.owes, []
        for _ in range(self.rng.randint(0, 2)):
            choice = self.steps(g, inside=True)
            if choice:
                out.append(self.rng.choice(choice))
                self.take(g, out[-1])
        for m in self.locks:
            if g.owes["unlock", m] and not before["unlock", m]:
                out.append(("unlock", m))
                self.take(g, out[-1])
        return tuple(out) if +g.owes == before else None

    def program(self):
        """One program that follows the rules, or None if the choices led nowhere."""
        team, rng = self.objects(), self.rng
        for g in team:
            while sum(g.owes.values()) or (len(g.ops) < 5 and rng.random() < 0.65):
                choice = self.steps(g)
                pays = [s for s in choice if s[0] in ("unlock", "done", "close", "range")]
                pays += [s for s in choice if s[0] in ("send", "receive") and g.owes[s[0] + "s", s[1]]]
                if len(g.ops) > 9 or not choice:
                    return None
                step = rng.choice(pays if pays and (len(g.ops) > 3 or rng.random() < 0.5) else choice)
                if step[0] == "range":
                    body = self.body(g)
                    if body is None:
                        return None
                    g.owes["drains", step[1]] -= 1
                    g.ops.append(("range", step[1], body))
                    continue
                self.take(g, step)
                if step[0] == "close":
                    g.ops.append(("wait", self.closer[step[1]]))
                g.ops.append(step)
        ops = [s for g in team for s in g.ops]
        if len(ops) < 3 or self.debts and not any(s[0] == "send" and s[1] in self.carries for s in ops):
            return None
        return tuple(tuple(g.ops) for g in team)


def run(rules, program, limit=60000):
    """Runs the program in every order and returns what goes wrong, if anything."""
    groups, channels = rules.groups, rules.channels
    start = (program, frozenset(), tuple(rules.pending[w] for w in groups), ((0, False),) * len(channels))
    seen, todo = {start}, [start]
    while todo:
        state = todo.pop()
        team, locked, counts, queues = state
        after = []

        def then(changes, locked=locked, count=None, queue=None):
            new = list(team)
            for i, rest in changes:
                new[i] = rest
            c, q = list(counts), list(queues)
            if count:
                c[count[0]] = count[1]
            if queue:
                q[queue[0]] = queue[1]
            after.append((tuple(new), locked, tuple(c), tuple(q)))

        for i, ops in enumerate(team):
            if not ops:
                continue
            kind, x, rest = ops[0][0], ops[0][1], ops[1:]
            again = ops[0][2] + ops if kind == "range" else rest
            if kind == "lock":
                if x not in locked:
                    then([(i, rest)], locked=locked | {x})
            elif kind == "unlock":
                then([(i, rest)], locked=locked - {x})
            elif kind in ("done", "wait"):
                w = groups.index(x)
                if kind == "done" and not counts[w]:
                    return "negative counter", state
                if kind == "done":
                    then([(i, rest)], count=(w, counts[w] - 1))
                elif not counts[w]:
                    then([(i, rest)])
            else:
                c = channels.index(x)
                queued, closed = queues[c]
                if kind in ("send", "close") and closed:
                    return "%s on a closed channel" % kind, state
                if kind == "close":
                    then([(i, rest)], queue=(c, (queued, True)))
                elif kind == "send" and queued < rules.capacity[x]:
                    then([(i, rest)], queue=(c, (queued + 1, False)))
                elif kind == "send" and not rules.capacity[x]:
                    for j, other in enumerate(team):
                        if j != i and other and other[0][0] in ("receive", "range") and other[0][1] == x:
                            then([(i, rest), (j, other[1:] if len(other[0]) == 2 else other[0][2] + other)])
                elif kind in ("receive", "range") and queued:
                    then([(i, again)], queue=(c, (queued - 1, closed)))
                elif kind in ("receive", "range") and closed:
                    then([(i, rest)])
        if not after and any(team):
            return "deadlock", state
        for state in after:
            if state not in seen:
                seen.add(state)
                todo.append(state)
        if len(seen) > limit:
            return "too many states", None
    return "ends", None


def main():
    options = argparse.ArgumentParser()
    options.add_argument("--seconds", type=float, default=40)
    options.add_argument("--seed", type=int, default=1)
    options.add_argument("--debts", action="store_true")
    options.add_argument("--without", choices=["order", "ends", "carried"])
    options = options.parse_args()
    rules = Rules(random.Random(options.seed), options.debts, options.without)
    results, shown, end = Counter(), False, time.time() + options.seconds
    while time.time() < end:
        program = rules.program()
        if program is None:
            continue
        result, state = run(rules, program)
        results[result] += 1
        if result not in ("ends", "too many states") and not shown:
            shown = True
            print(result, "with the order", sorted(rules.place, key=rules.place.get))
            print("capacity", rules.capacity, "messages carry", rules.carries)
            for ops, left in zip(program, state[0]):
                print("   ", ops, "stuck at", left[:1])
    print(dict(results))


main()
