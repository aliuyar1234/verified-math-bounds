"""Discover direct subgroup-transfer bounds for reference entropy."""

import argparse
import json
import os
from pathlib import Path
from r2_cert import F, decode_f, diff, flag, hyperplanes, indices, parts, supp, vectors
from r2_search import Search, Program, freeze
from math import ceil


def proxies(s, ordinary):
    if not os.environ.get("R2_PROXY"):
        return
    seeds = list(ordinary.shapes.values())
    if s.mode == "symrec":
        proxies = [f for f in seeds if (supp(f[0]) | f[1]).bit_count() <= 4]
    else:
        proxies = [f for f in seeds if (supp(f[0]) | f[1]).bit_count() <= 2]
    targets = {}
    for n, *_ in ordinary.brs:
        if n[0] != "cyc":
            continue
        w, v, k = n[1:]
        f = flag(w, v)
        targets[f] = True
        s.branch(("proxycyc", w, v, k))
    for n, *_ in ordinary.invs:
        if n[0] == "match":
            targets[decode_f(n[1])] = True
    for f in targets:
        s.invs.append(
            (
                ("proxymatch", f),
                s.m.row(("proxymatch", f), F(0), []),
                diff(
                    s.m.row(("proxymatch", f), F(1), []),
                    s.m.row(("proxymatch", f), F(0), []),
                ),
            )
        )
        for g in [f, *proxies]:
            for kind in ("X",) if s.mode == "symrec" else ("X", "Y"):
                s.push(("proxycap", kind, f, g))


def setup(mode, cap, large, depth):
    ordinary = Search("one", cap, large, depth)
    special = Search("kl", cap, large, depth)
    proof = Search.empty(mode)
    proof.m.reference_cap = 0
    for n, _ in ordinary.base:
        proof.push(n)
    for n, _, _ in ordinary.invs:
        proof.inverse(n)
    for n, *_ in ordinary.brs:
        proof.branch(n)
    for n, _ in special.base:
        if n[0] in ("klflag", "klpos", "cond", "revcond", "conv", "revconv", "bridge"):
            proof.push(("tr_" + n[0], *n[1:]))
    proxies(proof, ordinary)
    return proof, [
        n for n, _, _ in special.invs if n[0] in ("match", "mix", "ensemble", "general")
    ]


def run(args):
    data = json.loads(Path(args.data).read_text())
    curve = [tuple(map(F, p)) for p in data["curve"]]
    known = {e["id"]: F(e["bound"]) for e in data["identities"]}
    c = F(ceil(known["outer"] * 100000), 100000)
    general = F(ceil(known.get("gen", c + 1) * 100000), 100000)
    b = min(v for k, v in known.items() if k == "one" or k.startswith("symstep"))
    s, names = setup("symrec", args.cap, args.large, args.depth)
    initial = len(s.base)
    for j in range(args.steps):
        nstep = 1 + max(
            [-1]
            + [
                int(e["id"][7:])
                for e in data["identities"]
                if e["id"].startswith("symstep")
            ]
        )
        trial = F(ceil(b * 10000), 10000)
        s.m.reference_cap = trial
        s.m.pair_cap = F(
            ceil(
                min(
                    v for k, v in known.items() if k == "two" or k.startswith("twostep")
                )
                * 10000
            ),
            10000,
        )
        s.base = s.base[:initial]
        for n in names:
            key = ("tr_" + n[0], *n[1:])
            s.base.append((key, s.m.row(key, c, curve, general)))
        p = Program(s, c, curve, general)
        e = p.exact(s.m.primary(), "symstep" + str(nstep))
        e["reference_cap"] = str(trial)
        e["pair_cap"] = str(s.m.pair_cap)
        e["general"] = str(general)
        e["diagonal"] = str(c)
        val = F(e["bound"])
        print(
            "one-law transfer",
            nstep,
            float(trial) / 2,
            float(val) / 2,
            len(e["weights"]),
            flush=True,
        )
        if val >= b - F(1, 10000000):
            break
        b = val
        data["identities"].append(e)
        Path(args.data).write_text(json.dumps(data, separators=(",", ":")))


def pair_run(args):
    source = json.loads(Path(args.data).read_text())
    curve = [tuple(map(F, p)) for p in source["curve"]]
    known = {e["id"]: F(e["bound"]) for e in source["identities"]}
    c = F(ceil(known["outer"] * 100000), 100000)
    general = F(ceil(known.get("gen", c + 1) * 100000), 100000)
    bs = min(v for k, v in known.items() if k == "one" or k.startswith("symstep"))
    bt = min(v for k, v in known.items() if k == "two" or k.startswith("twostep"))
    bs = F(ceil(bs * 100000), 100000)
    ordinary = Search("two", args.cap, args.large, args.depth)
    s = Search.empty("tworec")
    s.m.reference_cap = bs
    for name, _ in ordinary.base:
        s.push(name)
    for name, *_ in ordinary.brs:
        s.branch(name)
    for name, *_ in ordinary.invs:
        s.inverse(name)
    fs = list(ordinary.shapes.values())
    names = []
    for f in fs:
        w, v = f
        for kind in ("X", "Y"):
            for z in [(), *list(k for k, b in hyperplanes(w))] if len(w) <= 4 else [()]:
                if z != w:
                    for shift in vectors(w) if len(w) <= 4 else [0, *w]:
                        for tag in ("cond", "revcond"):
                            s.push(("qbound", kind, tag, w, v, z, shift))
            s.push(("qbound", kind, "klpos", f))
            for shift in vectors(w) if len(w) <= 4 else [0, *w]:
                for j in indices(v ^ shift):
                    if s.m.colors[j] == kind:
                        s.push(("qbound", kind, "klflag", f, w, j, shift))
            for b in parts(w) + [1 << i for i in indices(v & ~supp(w))]:
                if not v & b or not v & ~b:
                    continue
                g = (tuple(a for a in w if a & b), v & b)
                h = (tuple(a for a in w if a & ~b), v & ~b)
                for tag in ("conv", "revconv"):
                    s.push(("qbound", kind, tag, g, h))
                    s.push(("qbound", kind, tag, h, g))
    for n, *_ in ordinary.invs:
        if n[0] == "match":
            s.push(("qmatch", n[1]))
        elif n[0] == "mix":
            s.push(("qmix", *n[1:]))
            p = F(n[3])
            for alpha in (max(0, 2 * p - 1), min(1, 2 * p)):
                s.push(("qcouple", n[1], n[2], str(p), str(alpha)))
        elif n[0] == "general":
            for k in ("X", "Y"):
                names.append(("qpair", *n[1:], k))
            for alpha in ("0", "1"):
                s.push(("qcouple", n[1], n[2], "1/2", alpha))
    proxies(s, ordinary)
    base = len(s.base)
    for j in range(args.steps):
        nstep = 1 + max(
            [-1]
            + [
                int(e["id"][7:])
                for e in source["identities"]
                if e["id"].startswith("twostep")
            ]
        )
        trial = F(ceil(bt * 10000), 10000)
        s.m.pair_cap = trial
        s.base = s.base[:base]
        s.base.extend((n, s.m.row(n, c, curve, general)) for n in names)
        e = Program(s, c, curve, general).exact(s.m.primary(), "twostep" + str(nstep))
        e["reference_cap"] = str(bs)
        e["pair_cap"] = str(trial)
        e["general"] = str(general)
        e["diagonal"] = str(c)
        val = F(e["bound"])
        print(
            "two-law transfer",
            nstep,
            float(trial),
            float(val),
            len(e["weights"]),
            flush=True,
        )
        if val >= bt - F(1, 10000000):
            break
        bt = val
        source["identities"].append(e)
        Path(args.data).write_text(json.dumps(source, separators=(",", ":")))


def kl_run(args):
    data = json.loads(Path(args.data).read_text())
    curve = [tuple(map(F, a)) for a in data["curve"]]
    known = {e["id"]: F(e["bound"]) for e in data["identities"]}
    c = F(ceil(known["outer"] * 1000000), 1000000)
    general = F(ceil(known.get("gen", c + 1) * 1000000), 1000000)
    bound = min(
        v for k, v in known.items() if k in ("outer", "kl") or k.startswith("klstep")
    )
    s = Search("kl", args.cap, args.large, args.depth)
    for e in data["identities"]:
        if e["mode"] != "kl":
            continue
        for n, _ in e["weights"]:
            n = freeze(n)
            if n[0].startswith("klself_"):
                n = (n[0][7:], *n[1:])
            if n[0] == "cyc":
                s.branch(n[:-1])
            elif n[0] in ("match", "mix", "general", "ensemble"):
                s.inverse(n)
            elif n[0] != "klplus":
                s.push(n)
    names = [n for n, _, _ in s.invs if n[0] in ("match", "mix", "ensemble")]
    base = len(s.base)
    first = 1 + max([-1] + [int(k[6:]) for k in known if k.startswith("klstep")])
    for step in range(first, first + args.steps):
        s.m.kl_cap = F(ceil(bound * 1000000), 1000000)
        s.base = s.base[:base]
        for n in names:
            z = ("klself_" + n[0], *n[1:])
            s.base.append((z, s.m.row(z, c, curve, general)))
        e = Program(s, c, curve, general).exact(s.m.primary(), "klstep" + str(step))
        val = F(e["bound"])
        print("KL recurrence", step, float(bound), float(val), flush=True)
        if val >= bound - F(1, 100000000):
            break
        e.update(diagonal=str(c), general=str(general), kl_cap=str(s.m.kl_cap))
        data["identities"].append(e)
        bound = val
        Path(args.data).write_text(json.dumps(data, separators=(",", ":")))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", required=True)
    ap.add_argument("--large", type=int, default=10)
    ap.add_argument("--cap", type=int, default=4)
    ap.add_argument("--depth", type=int, default=6)
    ap.add_argument("--steps", type=int, default=6)
    group = ap.add_mutually_exclusive_group()
    group.add_argument("--pair", action="store_true")
    group.add_argument("--kl", action="store_true")
    args = ap.parse_args()
    (kl_run if args.kl else pair_run if args.pair else run)(args)
