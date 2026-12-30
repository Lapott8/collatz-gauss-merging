#!/usr/bin/env python3
# Claude Science — the python cells of one conversation, exported 2026-12-30 05:19 UTC
# assembled by Claude Science from its record of each cell (the cell's code as read back after it ran) — the code that RAN, nothing re-derived but for ACCOUNT-ID-REMOVED, which stands for an account's folder in a path, and for a cell marked kept, which stands indented inside try/except and ends with the statement that failed; run it top to bottom in one interpreter
# In this repository the comments and the printed text are translated from Italian into English; the statements are unchanged.

# ── cell 1 · run_n969btc3nf3r6mqmmp5a6xj51a · succeeded ─────────────────────────────────────────────
import os, time, random, math
from collections import Counter, defaultdict
SRC = r'''
# Pair x = z, y = z + d, with z uniform in the pi-adic integers (pi = 1+i): the digits of z are drawn only
# when they are needed. Each point is an affine function of the part of z not read yet, zeta:
#     point = 3^a * pi^b * zeta + B.
# At every step the variable is changed (zeta' = 3^a0*zeta + beta, still uniform) so that the numbers stay small.
# Division time: one step = 3z+u if needed, then one division by pi.
P3 = [1]
PIP = [(1, 0)]
for _ in range(80):
    _r, _i = PIP[-1]; PIP.append((_r - _i, _r + _i))
def pow3(a):
    while len(P3) <= a: P3.append(P3[-1] * 3)
    return P3[a]
class Stop(Exception): pass

def canon(c):
    a, b = abs(c[0]), abs(c[1])
    return (a, b) if a >= b else (b, a)

def simulate(d, digit, Tmax, on_block=None, on_visit=None):
    X = [0, 0, 0, 0, 0]            # a, Re B, Im B, pending divisions, b
    Y = [0, d[0], d[1], 0, 0]
    nd = 0; t = 0; lev = 0         # lev = multiplications of y minus those of x
    N = 0; Z = 0; lastA = -1; c = None
    def draw():
        nonlocal nd
        e = digit()
        nd += 1
        for Pt in (X, Y):
            if e:
                pr, pi_ = PIP[Pt[4]]
                if Pt[0]:
                    m = pow3(Pt[0]); pr *= m; pi_ *= m
                Pt[1] += pr; Pt[2] += pi_
            Pt[4] += 1
    try:
        while t < Tmax:
            free = (X[3] == 0 and Y[3] == 0)
            lev0 = lev
            if free and lev == 0:
                c = (Y[1] - X[1], Y[2] - X[2])
            px = py = -1
            for idx, Pt in ((0, X), (1, Y)):
                if Pt[3] > 0:
                    re, im = Pt[1], Pt[2]
                    Pt[1] = (re + im) >> 1; Pt[2] = (im - re) >> 1; Pt[3] -= 1; Pt[4] -= 1
                else:
                    while Pt[4] < 1: draw()
                    re, im = Pt[1], Pt[2]
                    if (re + im) & 1:
                        while Pt[4] < 3: draw()
                        re, im = Pt[1], Pt[2]
                        s = 1 if (re + im) % 4 == 1 else -1
                        if re & 1: re = 3 * re + s; im = 3 * im
                        else: re = 3 * re; im = 3 * im + s
                        Pt[0] += 1; Pt[3] = 2; par = 1
                    else:
                        par = 0
                    Pt[1] = (re + im) >> 1; Pt[2] = (im - re) >> 1; Pt[4] -= 1
                    if idx == 0: px = par
                    else: py = par
            if px == 1: lev -= 1
            if py == 1: lev += 1
            if free and px != py:          # active time
                N += 1
                if lastA >= 0 and on_block is not None: on_block(lev0, t - lastA)
                lastA = t
                if lev0 == 0:
                    Z += 1
                    if on_visit is not None: on_visit(c)
            t += 1
            a0 = X[0] if X[0] <= Y[0] else Y[0]
            Bq = X if X[0] == a0 else Y
            bq = Bq[4]
            if bq == 0:
                br, bi = Bq[1], Bq[2]
            else:
                pr, pi_ = PIP[bq]; re, im = Bq[1], Bq[2]; h = 1 << (bq - 1)
                br = (re * pr + im * pi_ + h) >> bq; bi = (im * pr - re * pi_ + h) >> bq
            if a0 or br or bi:
                for Pt in (X, Y):
                    k = Pt[0] - a0
                    pr, pi_ = PIP[Pt[4]]
                    if k:
                        m = pow3(k); pr *= m; pi_ *= m
                    Pt[1] -= pr * br - pi_ * bi; Pt[2] -= pr * bi + pi_ * br
                    Pt[0] = k
            if lev == 0 and X[1] == Y[1] and X[2] == Y[2]:
                return {"fused": True, "t": t, "nd": nd, "N": N, "Z": Z, "lastA": lastA}
    except Stop:
        return {"fused": False, "t": t, "nd": nd, "N": N, "Z": Z, "lastA": lastA, "stop": True}
    return {"fused": False, "t": t, "nd": nd, "N": N, "Z": Z, "lastA": lastA}
'''
cache = os.environ["CS_WORKDIR"] + "/.cache"; os.makedirs(cache, exist_ok=True)
open(cache + "/coppia_sim.py", "w").write(SRC)
exec(SRC)

# Check 1: exact enumeration. For every string of k digits, the pair is "decided" if it merges without asking
# for a digit beyond the k-th. Expected (exact counts already made, also in Lean): 744 of 4096 at k = 12, 15,924 of 65,536 at k = 16.
def count_decided(d, k):
    n = 0
    for s in range(1 << k):
        pos = 0
        def digit():
            nonlocal pos
            if pos >= k: raise Stop()
            e = (s >> pos) & 1; pos += 1
            return e
        if simulate(d, digit, 10 * k + 50)["fused"]: n += 1
    return n
t0 = time.time()
for k, atteso in ((12, 744), (16, 15924)):
    print("d = 1, k =", k, "decided:", count_decided((1, 0), k), "expected:", atteso)
print("seconds", round(time.time() - t0, 1), "| processors:", os.cpu_count())

# Check 2 and timings: 1000 random pairs, d = 1, up to 16,384 steps
rng = random.Random(20261230)
digit = lambda: rng.getrandbits(1)
t0 = time.time(); res = [simulate((1, 0), digit, 1 << 14) for _ in range(1000)]
el = time.time() - t0; steps = sum(r["t"] for r in res)
print("1000 pairs:", round(el, 1), "s,", steps, "steps,", round(1e6 * el / steps, 2), "microseconds per step")
print("merged:", sum(r["fused"] for r in res), "| mean Z:", sum(r["Z"] for r in res) / 1000, "| mean N (merged):", sum(r["N"] for r in res if r["fused"]) / max(1, sum(r["fused"] for r in res)))
for k in (12, 16, 20, 24):
    print("  proportion decided within", k, "digits:", sum(1 for r in res if r["fused"] and r["nd"] <= k) / 1000)

# ── cell 2 · run_gdtzr25cgtpb4n03wrh6w9pwaj · succeeded ─────────────────────────────────────────────
import os, sys, time, math, json, pickle, multiprocessing as mp
cache = os.environ["CS_WORKDIR"] + "/.cache"
BSRC = r'''
import os, random
from collections import Counter
exec(open(os.path.dirname(os.path.abspath(__file__)) + "/coppia_sim.py").read())

def v2(n):
    n = abs(n); j = 0
    while n % 2 == 0: n //= 2; j += 1
    return j

def batch(args):
    d, seed, npairs, Tmax = args
    rng = random.Random(seed)
    digit = lambda: rng.getrandbits(1)
    pairs = []                      # (merged, t, digits, N, Z)
    blk = {}                        # |level| (capped at 64) -> [n, sum, sum of squares]
    blkv = {}                       # v2(level), only |level| >= 16 -> same
    trans = Counter()               # transitions between gaps at consecutive active times of level 0
    exc = []                        # long excursions: (active times, division steps)
    for _ in range(npairs):
        st = {"nb": 0, "sd": 0, "prev": "inizio"}
        def on_block(lev0, dur):
            st["nb"] += 1; st["sd"] += dur
            a = abs(lev0); k = a if a < 64 else 64
            e = blk.get(k)
            if e is None: blk[k] = [1, dur, dur * dur]
            else: e[0] += 1; e[1] += dur; e[2] += dur * dur
            if a >= 16:
                j = v2(lev0); e = blkv.get(j)
                if e is None: blkv[j] = [1, dur, dur * dur]
                else: e[0] += 1; e[1] += dur; e[2] += dur * dur
        def on_visit(c):
            cc = canon(c)
            trans[(st["prev"], cc)] += 1
            if st["nb"] >= 256: exc.append((st["nb"], st["sd"]))
            st["nb"] = 0; st["sd"] = 0; st["prev"] = cc
        r = simulate(d, digit, Tmax, on_block, on_visit)
        trans[(st["prev"], "fusa" if r["fused"] else "tagliata")] += 1
        pairs.append((r["fused"], r["t"], r["nd"], r["N"], r["Z"]))
    return {"pairs": pairs, "blk": blk, "blkv": blkv, "trans": trans, "exc": exc}
'''
open(cache + "/coppia_batch.py", "w").write(BSRC)
if cache not in sys.path: sys.path.insert(0, cache)
import importlib, coppia_batch; importlib.reload(coppia_batch)

def run_d(d, npairs, Tmax, seed0, nproc=4, chunk=500):
    jobs = [(d, seed0 + j, chunk, Tmax) for j in range(npairs // chunk)]
    t0 = time.time()
    with mp.get_context("fork").Pool(nproc) as pool: outs = pool.map(coppia_batch.batch, jobs, chunksize=1)
    pairs = []; blk = {}; blkv = {}; trans = {}; exc = []
    for o in outs:
        pairs += o["pairs"]; exc += o["exc"]
        for src, dst in ((o["blk"], blk), (o["blkv"], blkv)):
            for k, e in src.items():
                f = dst.setdefault(k, [0, 0, 0]); f[0] += e[0]; f[1] += e[1]; f[2] += e[2]
        for k, v in o["trans"].items(): trans[k] = trans.get(k, 0) + v
    return {"d": d, "Tmax": Tmax, "pairs": pairs, "blk": blk, "blkv": blkv, "trans": trans, "exc": exc, "sec": time.time() - t0}

def report(R):
    pairs = R["pairs"]; n = len(pairs); Tmax = R["Tmax"]
    fused = sum(1 for p in pairs if p[0]); print("d =", R["d"], "| pairs", n, "| merged", fused, "| not merged within", Tmax, "steps:", n - fused, "| seconds", round(R["sec"]))
    Zs = [p[4] for p in pairs]; mZ = sum(Zs) / n; sZ = math.sqrt(sum((z - mZ) ** 2 for z in Zs) / (n - 1) / n)
    print("  Z = active times at level 0: mean", round(mZ, 4), "+-", round(sZ, 4), "(censored pairs count only up to the cut) | max", max(Zs))
    print("  digits minus steps at merging: min", min(p[2] - p[1] for p in pairs if p[0]), "max", max(p[2] - p[1] for p in pairs if p[0]))
    print("  tails: t, P(tau > t), P*sqrt(t), +-")
    out = {"EZ": mZ, "EZ_se": sZ, "tail": {}, "tailN": {}}
    j = 8
    while (1 << j) <= Tmax // 2:
        t = 1 << j; q = sum(1 for p in pairs if (not p[0]) or p[1] > t) / n; se = math.sqrt(q * (1 - q) / n)
        print("   ", t, round(q, 5), round(q * math.sqrt(t), 3), round(se * math.sqrt(t), 3)); out["tail"][t] = (q, se); j += 2
    print("  active times: n, P(N > n), P*sqrt(pi n), +-   (to be compared with the mean of Z)")
    for m in (16, 64, 256, 1024, 4096, 16384):
        if m * 12 > Tmax: break
        q = sum(1 for p in pairs if p[3] > m) / n; se = math.sqrt(q * (1 - q) / n)
        print("   ", m, round(q, 5), round(q * math.sqrt(math.pi * m), 3), round(se * math.sqrt(math.pi * m), 3)); out["tailN"][m] = (q, se)
    print("  mean duration of the blocks by |level|:")
    row = []
    for k in sorted(R["blk"]):
        c, s, s2 = R["blk"][k]; mu = s / c; sd = math.sqrt(max(s2 / c - mu * mu, 0))
        if k <= 12 or k in (16, 24, 32, 48, 64): row.append("%s%d: %.3f+-%.3f (n=%d)" % (">=" if k == 64 else "", k, mu, sd / math.sqrt(c), c))
    print("    " + " | ".join(row))
    tot = [0, 0, 0]
    for k, e in R["blk"].items():
        if k >= 16: tot[0] += e[0]; tot[1] += e[1]; tot[2] += e[2]
    mu_far = tot[1] / tot[0]; se_far = math.sqrt((tot[2] / tot[0] - mu_far ** 2) / tot[0])
    print("  by v2(level), only |level| >= 16:", " | ".join("%d: %.3f+-%.3f" % (j, e[1] / e[0], math.sqrt(max(e[2] / e[0] - (e[1] / e[0]) ** 2, 0) / e[0])) for j, e in sorted(R["blkv"].items()) if e[0] >= 2000))
    print("  mu far from 0 (|level| >= 16):", round(mu_far, 4), "+-", round(se_far, 4), "(naive error, blocks are not independent)")
    ex = R["exc"]
    if ex:
        big = [e for e in ex if e[0] >= 4096]; allr = sum(e[1] for e in ex) / sum(e[0] for e in ex)
        print("  long excursions (>= 256 active times):", len(ex), "steps per active time", round(allr, 4), "| with >= 4096 active times:", len(big), (round(sum(e[1] for e in big) / sum(e[0] for e in big), 4) if big else ""))
        rr = sorted(e[1] / e[0] for e in big)
        if len(rr) >= 20: print("    ratio per excursion (>= 4096): 5%%, median, 95%%: %.3f %.3f %.3f" % (rr[len(rr) // 20], rr[len(rr) // 2], rr[-len(rr) // 20]))
    out["mu_far"] = mu_far; out["C_pred"] = math.sqrt(mu_far / math.pi) * mZ
    print("  predicted constant sqrt(mu/pi) * E[Z] =", round(out["C_pred"], 3), "(with Z not corrected for the censored pairs)")
    return out

R1 = run_d((1, 0), 40000, 1 << 20, 20270101)
pickle.dump(R1, open(cache + "/costante_d_1_0.pkl", "wb"))
S1 = report(R1)

# ── cell 3 · run_qqzkhee98rm98tgz4yvc5p1cyt · succeeded ─────────────────────────────────────────────
import os, sys, pickle, math, time
cache = os.environ["CS_WORKDIR"] + "/.cache"
if "run_d" not in globals() or "R1" not in globals():
    raise RuntimeError("the previous cell is needed (run_d, report, R1)")
ALL = {(1, 0): R1}
SUM = {(1, 0): S1}
for d, seed in (((1, 1), 20270201), ((3, 0), 20270301), ((5, 2), 20270401), ((1000, 777), 20270501)):
    R = run_d(d, 20000, 1 << 18, seed)
    pickle.dump(R, open(cache + "/costante_d_%d_%d.pkl" % d, "wb"))
    ALL[d] = R; SUM[d] = report(R); print()

print("SUMMARY: d, measured E[Z] (+ correction for the censored pairs), predicted constant sqrt(8/pi)*E[Z], measured tail P(tau>t)*sqrt(t) at t = 4096 and 65536")
for d, R in ALL.items():
    n = len(R["pairs"]); cens = sum(1 for p in R["pairs"] if not p[0]) / n
    ez = SUM[d]["EZ"]; ezc = ez / (1 - cens) if d == (1, 0) else ez + cens * SUM[(1, 0)]["EZ"]
    t1 = SUM[d]["tail"][4096]; t2 = SUM[d]["tail"][65536]
    print("  d = %s: E[Z] = %.3f +- %.3f (corrected about %.3f) | predicted %.3f | measured %.3f +- %.3f and %.3f +- %.3f" % (d, ez, SUM[d]["EZ_se"], ezc, math.sqrt(8 / math.pi) * ezc, t1[0] * 64, t1[1] * 64, t2[0] * 256, t2[1] * 256))

# Chain of the gaps c at the active times of level 0, for d = 1 (c up to the 8 symmetries of the square)
tr = R1["trans"]; tot = {}; fus = {}; cut = {}
for (a, b), v in tr.items():
    if a == "inizio": continue
    tot[a] = tot.get(a, 0) + v
    if b == "fusa": fus[a] = fus.get(a, 0) + v
    if b == "tagliata": cut[a] = cut.get(a, 0) + v
allv = sum(tot.values()); print("\nd = 1: active times at level 0 in all:", allv, "| distinct gaps:", len(tot))
print("  gap c, proportion of the active times at level 0, probability that the next event is the merging (with no other active time at level 0)")
for c, v in sorted(tot.items(), key=lambda kv: -kv[1])[:14]:
    print("   ", c, "|c|^2 =", c[0] ** 2 + c[1] ** 2, "| %.4f | %.4f" % (v / allv, fus.get(c, 0) / v))
big = sum(v for c, v in tot.items() if c[0] ** 2 + c[1] ** 2 > 100); print("  proportion with |c|^2 > 100:", round(big / allv, 5), "| largest |c|^2:", max(c[0] ** 2 + c[1] ** 2 for c in tot))
# distribution of Z for d = 1
from collections import Counter
cz = Counter(p[4] for p in R1["pairs"]); n = len(R1["pairs"])
print("  P(Z >= j), j = 1..16:", " ".join("%.4f" % (sum(v for z, v in cz.items() if z >= j) / n) for j in range(1, 17)))

# ── A separate Python from here: the variables above aren't in it. This file is missing a cell that ran in this Python session. If you re-run the file, the cells below may give different results ──

# ── cell 4 · run_709p96z7xzjx2zza81cv5t3z31 · succeeded ─────────────────────────────────────────────
import numpy as np, time, math
from fractions import Fraction
from collections import defaultdict
# Note: in the previous cell the merging was counted only at common free times, that is up to 2 steps after
# the first step at which the two points coincide; for this reason the count of decided classes did not match (592 and 14,000).
# Here the merging is the first step t with level 0 and equal points, and the digit need is t + 2.

def legge_escursione(L):
    prob = defaultdict(Fraction); front = {(1, 2): Fraction(1)}
    for _ in range(4 * L):
        new = defaultdict(Fraction)
        for (t, g), p in front.items():
            if t > L: continue
            if g == 2:
                new[(t + 1, 1)] += p / 2; new[(t + 2, 1)] += p / 2
            else:
                prob[t + 1] += p / 2; new[(t + 1, 2)] += p / 2
        front = new
    return prob
PE = legge_escursione(200)
print("law of the duration E of the active excursion, P(E = e), e = 3..10:", [str(PE[e]) for e in range(3, 11)])
print("  sum up to 200: %.12f | mean: %.9f (expected 6) | P(E > 40) = %.2e" % (float(sum(PE.values())), float(sum(e * p for e, p in PE.items())), float(1 - sum(p for e, p in PE.items() if e <= 40))))

def vstep(r, i, p):
    free = p == 0
    odd = free & (((r + i) & 1) == 1)
    s = np.where(((r + i) % 4) == 1, 1, -1)
    rodd = (r & 1) == 1
    r2 = np.where(odd, 3 * r + np.where(rodd, s, 0), r)
    i2 = np.where(odd, 3 * i + np.where(rodd, 0, s), i)
    return (r2 + i2) >> 1, (i2 - r2) >> 1, np.where(odd, 2, np.where(p > 0, p - 1, 0)).astype(np.int8), odd

def esatto(k, d=(1, 0), chunk=1 << 20, L=10):
    h = k // 2; n = 1 << h; tot = n * n; Tmax = k - 3
    Zsum = 0; fuse = 0; starts = 0; cntE = defaultdict(int)
    for a0 in range(0, tot, chunk):
        idx = np.arange(a0, min(a0 + chunk, tot), dtype=np.int64)
        xr = idx % n; xi = idx // n; yr = xr + d[0]; yi = xi + d[1]
        px = np.zeros(len(idx), np.int8); py = px.copy()
        lev = np.zeros(len(idx), np.int16); alive = np.ones(len(idx), bool)
        es = np.full(len(idx), -1, np.int16)
        for t in range(Tmax + 2):
            com = (px == 0) & (py == 0)
            newf = alive & (lev == 0) & (xr == yr) & (xi == yi)
            fuse += int(newf.sum()); alive &= ~newf          # t <= k - 2, need t + 2 <= k
            end = com & (es >= 0)
            if end.any():
                dur = (t - es)[end & (es <= Tmax - L)]
                for e in np.unique(dur): cntE[int(e)] += int((dur == e).sum())
                es[end] = -1
            if t > Tmax: break
            act = alive & com & (((xr + xi) & 1) != ((yr + yi) & 1))
            Zsum += int((act & (lev == 0)).sum())
            es[act] = t
            if t <= Tmax - L: starts += int(act.sum())
            xr, xi, px, ox = vstep(xr, xi, px); yr, yi, py, oy = vstep(yr, yi, py)
            lev += oy.astype(np.int16) - ox.astype(np.int16)
    return dict(k=k, tot=tot, Zsum=Zsum, fuse=fuse, starts=starts, cntE=dict(cntE))

attesi = {12: 744, 16: 15924, 20: None, 24: None}
for k in (12, 16, 20, 24):
    t0 = time.time(); R = esatto(k); L = 10; S = R["starts"]
    print("\nk = %d: classes %d | merged with need <= k: %d (%.3f%%)%s | seconds %.0f" % (k, R["tot"], R["fuse"], 100 * R["fuse"] / R["tot"], "" if attesi[k] is None else " | expected %d: %s" % (attesi[k], R["fuse"] == attesi[k]), time.time() - t0))
    print("  active times at level 0 within step k - 3: %d, that is %.6f per class (exact lower bound for E[Z])" % (R["Zsum"], R["Zsum"] / R["tot"]))
    if S:
        ok = all(Fraction(R["cntE"].get(e, 0)) == S * PE[e] for e in range(3, L + 1))
        print("  active excursions started within step k - 13: %d | frequencies of the durations 3..10 exactly equal to the law: %s" % (S, ok))
lb = R["Zsum"] / R["tot"]
print("\nf_20(1) and f_24(1) already known: 29.213%% and 33.270%%")
print("Lower bound for d = 1: sqrt(6/pi) * %.4f = %.4f | for every d: sqrt(6/pi) = %.4f | Theorem 11, for large k: sqrt(3/pi) = %.4f" % (lb, math.sqrt(6 / math.pi) * lb, math.sqrt(6 / math.pi), math.sqrt(3 / math.pi)))

