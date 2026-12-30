#!/usr/bin/env python3
# Claude Science — the python cells of one conversation, exported 2026-12-30 12:58 UTC
# assembled by Claude Science from its record of each cell (the cell's code as read back after it ran) — the code that RAN, nothing re-derived but for ACCOUNT-ID-REMOVED, which stands for an account's folder in a path, and for a cell marked kept, which stands indented inside try/except and ends with the statement that failed; run it top to bottom in one interpreter
# In this repository the comments and the printed text are translated from Italian into English; the statements are unchanged.

# ── cell 1 · run_wd9mt6hdwyk333axz4f4w4s39z · succeeded ─────────────────────────────────────────────
import os, time, textwrap, importlib.util, numpy as np
W = os.environ["CS_WORKDIR"]; C = W + "/.cache"; os.makedirs(C, exist_ok=True)
src = r'''
import sys, pickle, random, time
import numpy as np

# ---------- direct simulator (exact integers) to sample the states ----------
def odd(a, b): return (a + b) & 1
def unit(a, b):
    if a & 1:
        return (1, 0) if ((a & 3) == 1) == ((b & 3) == 0) else (-1, 0)
    return (0, 1) if ((b & 3) == 1) == ((a & 3) == 0) else (0, -1)
def divpi(a, b): return ((a + b) >> 1, (b - a) >> 1)

def sample_states(seed, Ks, per, bits=200, TMAX=1024):
    """States (K, c) at common free times of pairs z, z+1: o = 3^K b + c, b = point with fewer odd steps."""
    rng = random.Random(seed)
    need = {(K, p): per for K in Ks for p in (0, 1)}
    out = []
    while any(v > 0 for v in need.values()):
        x = (rng.getrandbits(bits), rng.getrandbits(bits)); y = (x[0] + 1, x[1])
        fx = fy = 0; k = 0; cand = {}
        for t in range(TMAX):
            if fx == 0 and fy == 0 and abs(k) in Ks:
                K = abs(k); o, b = (y, x) if k > 0 else (x, y)
                c = (o[0] - 3**K * b[0], o[1] - 3**K * b[1])
                key = (K, (c[0] + c[1]) & 1)
                n_seen = cand.get(key, (0, None))[0] + 1
                if rng.random() < 1.0 / n_seen: cand[key] = (n_seen, c)
                else: cand[key] = (n_seen, cand[key][1])
            if fx > 0: x = divpi(*x); fx -= 1
            elif odd(*x):
                u = unit(*x); x = divpi(3*x[0] + u[0], 3*x[1] + u[1]); fx = 2; k -= 1
            else: x = divpi(*x)
            if fy > 0: y = divpi(*y); fy -= 1
            elif odd(*y):
                u = unit(*y); y = divpi(3*y[0] + u[0], 3*y[1] + u[1]); fy = 2; k += 1
            else: y = divpi(*y)
            if x == y and fx == fy and k == 0: break
        for key, (_, c) in cand.items():
            if need.get(key, 0) > 0:
                need[key] -= 1; out.append((key[0], c))
    return out

# ---------- exact enumeration ----------
def step(a, b, f):
    free = (f == 0)
    isodd = free & (((a + b) & 1) == 1)
    aodd = (a & 1) == 1
    a3 = a & 3; b3 = b & 3
    sa = np.where((a3 == 1) == (b3 == 0), 1, -1)
    sb = np.where((b3 == 1) == (a3 == 0), 1, -1)
    ur = np.where(aodd, sa, 0); ui = np.where(aodd, 0, sb)
    code = np.where(aodd, np.where(sa == 1, 0, 1), np.where(sb == 1, 2, 3)).astype(np.int64)
    a = np.where(isodd, 3 * a + ur, a); b = np.where(isodd, 3 * b + ui, b)
    assert not ((a + b) & 1).any(), "inexact division"
    a, b = (a + b) >> 1, (b - a) >> 1
    f = np.where(isodd, 2, np.maximum(f - 1, 0)).astype(np.int8)
    return a, b, f, isodd, code

def Hk(key):
    _, cnt = np.unique(key, return_counts=True)
    N = key.size
    return float(np.log2(N) - (cnt * np.log2(cnt)).sum() / N)

def itinerari(K, c, n, shift=None):
    m = n // 2; N = 1 << m; T = n - 2
    A = np.arange(N, dtype=np.int64)
    ba = np.repeat(A, N); bb = np.tile(A, N)
    if shift is not None:            # another representative of the same class mod pi^n
        ba = ba + shift[0] * N; bb = bb + shift[1] * N
    p = 3 ** K
    oa = p * ba + c[0]; ob = p * bb + c[1]
    fb = np.zeros(ba.size, np.int8); fo = np.zeros(ba.size, np.int8)
    Sb = np.zeros(ba.size, np.int64); So = np.zeros(ba.size, np.int64)
    Ub = np.ones(ba.size, np.int64); Uo = np.ones(ba.size, np.int64); Ur = np.ones(ba.size, np.int64)
    u1 = np.full(ba.size, -1, np.int64)
    for t in range(T):
        ba, bb, fb, ib, cb = step(ba, bb, fb)
        oa, ob, fo, io, co = step(oa, ob, fo)
        Sb |= ib.astype(np.int64) << t; So |= io.astype(np.int64) << t
        Ub = np.where(ib, Ub * 4 + cb, Ub); Uo = np.where(io, Uo * 4 + co, Uo)
        if t == 0: u1 = np.where(ib, cb, -1)
        else: Ur = np.where(ib, Ur * 4 + cb, Ur)
    return T, Sb, So, Ub, Uo, Ur, u1

def analizza(K, c, n, Lgrid):
    T, Sb, So, Ub, Uo, Ur, u1 = itinerari(K, c, n)
    M = Sb & So
    r = dict(K=K, c=c, n=n, T=T, c_dispari=int((c[0] + c[1]) & 1))
    # pi-adic valuation of c
    w = 0; a, b = c
    if (a, b) != (0, 0):
        while (a + b) & 1 == 0: a, b = (a + b) >> 1, (b - a) >> 1; w += 1
    r["w"] = w
    # --- part A: information balance over T steps, all classes ---
    kSS = Sb | (So << T)
    r["H_Sb"] = Hk(Sb); r["H_So"] = Hk(So); r["H_SbSo"] = Hk(kSS)
    kbU = Sb | (Ub << T); koU = So | (Uo << T)
    r["H_SbUb"] = Hk(kbU); r["H_SoUo"] = Hk(koU)
    inv = np.unique(kbU, return_inverse=True)[1].astype(np.int64)
    r["H_tutto"] = Hk(inv | (koU << (n + 1)))
    r["H_Ub_dato_So"] = Hk(So | (Ub << T)) - r["H_So"]
    kSoM = So | (M << T); H_SoM = Hk(kSoM)
    r["H_Ub_dato_So_M"] = Hk(kSoM | (Ub << (2 * T))) - H_SoM
    r["H_Sb_dato_So_M"] = r["H_SbSo"] - H_SoM
    r["H_Ub_dato_Sb_So"] = Hk(kSS | (Ub << (2 * T))) - r["H_SbSo"]
    # --- part B: the first unit of b (b odd at time 0), horizon L ---
    sel = u1 >= 0
    sSb, sSo, sM, su, sUr = Sb[sel], So[sel], M[sel], u1[sel], Ur[sel]
    r["H_u1"] = Hk(su)
    cur = {"A": [], "B": [], "C": []}
    for L in Lgrid:
        if L > T: continue
        mk = (1 << L) - 1
        kA = sSo & mk; kB = kA | ((sM & mk) << T); kC = kA | ((sSb & mk) << T)
        cur["A"].append((L, Hk(kA | (su << 2 * T)) - Hk(kA)))
        cur["B"].append((L, Hk(kB | (su << 2 * T)) - Hk(kB)))
        cur["C"].append((L, Hk(kC | (su << 2 * T)) - Hk(kC)))
    r["curve"] = cur
    # first unit given the two schedules and the OTHER units of b (horizon T)
    kD = np.unique(sSb | (sSo << T), return_inverse=True)[1].astype(np.int64) | (sUr << (n + 1))
    r["H_u1_dato_Sb_So_altre"] = Hk(kD | (su << 60)) - Hk(kD)
    return r

def lavoro(args):
    K, c, n, Lgrid = args
    return analizza(K, c, n, Lgrid)

if __name__ == "__main__":
    import multiprocessing as mp
    n = int(sys.argv[1]); per = int(sys.argv[2]); seed = int(sys.argv[3]); nproc = int(sys.argv[4]); out = sys.argv[5]
    Ks = [int(v) for v in sys.argv[6].split(",")]
    Lgrid = [1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22]
    t0 = time.time()
    st = sample_states(seed, Ks, per)
    print("states sampled:", len(st), "in", round(time.time() - t0, 1), "s", flush=True)
    with mp.Pool(nproc) as pool:
        res = []
        for i, r in enumerate(pool.imap_unordered(lavoro, [(K, c, n, Lgrid) for K, c in st])):
            res.append(r)
            if (i + 1) % 20 == 0: print(i + 1, "done,", round(time.time() - t0, 1), "s", flush=True)
            if (i + 1) % 20 == 0 or i + 1 == len(st):
                try: pickle.dump(res, open(out, "wb"))
                except Exception as e: print("saving failed:", e)
    print("end", len(res), round(time.time() - t0, 1), "s")
'''
open(C + "/concilio_enum.py", "w").write(src)
spec = importlib.util.spec_from_file_location("concilio_enum", C + "/concilio_enum.py"); ce = importlib.util.module_from_spec(spec); spec.loader.exec_module(ce)
print("cpu:", os.cpu_count())
t0 = time.time(); st = ce.sample_states(1, [5], 1); print("states:", st, round(time.time()-t0,2), "s")
K, c = st[0]
# check: the itineraries over T = n-2 steps depend only on the class mod pi^n
for n in (16,):
    r1 = ce.itinerari(K, c, n); r2 = ce.itinerari(K, c, n, shift=(12345, -777))
    print("n", n, "same itinerary with another representative:", all((a == b).all() for a, b in zip(r1[1:], r2[1:])))
for n in (18, 20):
    t0 = time.time(); r = ce.analizza(K, c, n, [1,2,3,4,5,6,8,10,12,14,16,18,20,22]); dt = time.time() - t0
    print("n", n, "time", round(dt, 1), "s")
    for k_, v in r.items():
        if k_ != "curve": print("  ", k_, v if not isinstance(v, float) else round(v, 4))
    for nm in "ABC": print("  curve", nm, [(L, round(h, 3)) for L, h in r["curve"][nm]])

# ── cell 2 · run_34p4331dcs7dyjtvamh2scex22 · succeeded ─────────────────────────────────────────────
import os, subprocess, sys, time
W = os.environ["CS_WORKDIR"]; C = W + "/.cache"
t0 = time.time()
p = subprocess.run([sys.executable, C + "/concilio_enum.py", "20", "20", "2026", "4", C + "/concilio_n20.pkl", "3,4,5,6,7,8"],
                   capture_output=True, text=True)
print(p.stdout[-3000:]); print("stderr:", p.stderr[-1500:]); print("exit code", p.returncode, round(time.time() - t0, 1), "s")

# ── cell 3 · run_w1wfnsftbwgwcaf8dmq5ncahkp · succeeded ─────────────────────────────────────────────
import os, time, importlib.util, sys, pickle, numpy as np
W = os.environ["CS_WORKDIR"]; C = W + "/.cache"
src = r'''
import sys, os, pickle, random, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from concilio_enum import sample_states, step

def sched(oa, ob, steps, units=False):
    f = np.zeros(oa.size, np.int8); S = np.zeros(oa.size, np.int64); U = []
    for t in range(steps):
        oa, ob, f, io, co = step(oa, ob, f)
        S |= io.astype(np.int64) << t
        if units: U.append(np.where(io, co, -1))
    return (S, U) if units else S

def rot(gr, gi, code):          # unit (1, -1, i, -i) times g
    if code == 0: return gr, gi
    if code == 1: return -gr, -gi
    if code == 2: return -gi, gr
    return gi, -gr

def un_campione(K, c, rng, Lmax, Lgrid, cap=2_000_000, controlla=False):
    """Random itinerary of b (odd at time 0); then ALL the unit sequences of b, for the fixed schedule
    of b, that give o = 3^K b + c the same schedule in the first L steps (exact search with pruning)."""
    Mb = Lmax // 2 + 2; MOD = 1 << Mb
    times = [0]; t = 3
    while t < Lmax:
        if rng.random() < 0.5: times.append(t); t += 3
        else: t += 1
    m = len(times); U = [rng.randrange(4) for _ in range(m)]
    inv3 = pow(3, -1, MOD); g = []
    pr, pim, tcur, i3 = 1, 0, 0, 1
    for tj in times:
        while tcur < tj: pr, pim = pr - pim, pr + pim; tcur += 1
        i3 = (i3 * inv3) % MOD
        g.append(((-i3 * pr) % MOD, (-i3 * pim) % MOD))     # b = - sum_j 3^-j u_j pi^t_j
    ba = bb = 0; truekey = 0
    for j in range(m):
        ur, ui = rot(g[j][0], g[j][1], U[j]); ba = (ba + ur) % MOD; bb = (bb + ui) % MOD; truekey |= U[j] << (2 * j)
    p = 3 ** K
    if controlla:                # the reconstructed b does have the wanted itinerary
        S, Us = sched(np.array([ba], np.int64), np.array([bb], np.int64), Lmax, units=True)
        want = sum(1 << tj for tj in times)
        assert int(S[0]) == want, "wrong schedule of b"
        assert [int(Us[tj][0]) for tj in times] == U, "wrong units of b"
    target = int(sched(np.array([(p * ba + c[0]) % MOD], np.int64), np.array([(p * bb + c[1]) % MOD], np.int64), Lmax)[0])
    ca = np.zeros(1, np.int64); cb = np.zeros(1, np.int64); key = np.zeros(1, np.int64); res = {}
    for j, tj in enumerate(times):
        gr, gi = g[j]; na, nb, nk = [], [], []
        for code in range(4):
            ur, ui = rot(gr, gi, code)
            na.append((ca + ur) % MOD); nb.append((cb + ui) % MOD); nk.append(key | (code << (2 * j)))
        ca = np.concatenate(na); cb = np.concatenate(nb); key = np.concatenate(nk)
        tnext = times[j + 1] if j + 1 < m else Lmax
        S = sched((p * ca + c[0]) % MOD, (p * cb + c[1]) % MOD, tnext)
        tk = truekey & ((1 << (2 * (j + 1))) - 1)
        for L in Lgrid:
            if tj < L <= tnext:
                mk = (1 << L) - 1
                kk = key[(S & mk) == (target & mk)]
                cnt = np.bincount(kk & 3, minlength=4).astype(float)
                assert cnt[U[0]] > 0, "the true case is not among the compatible ones"
                q = cnt / cnt.sum(); q = q[q > 0]
                same = int(((kk >> 2) == (tk >> 2)).sum())
                res[L] = (float(-(q * np.log2(q)).sum()), float(np.log2(cnt.sum())), float(np.log2(same)), j + 1)
        mk = (1 << tnext) - 1
        keep = (S & mk) == (target & mk)
        ca, cb, key = ca[keep], cb[keep], key[keep]
        if ca.size > cap: return None
    return res

def lavoro(args):
    K, c, seed, ns, Lmax, Lgrid = args
    rng = random.Random(seed); out = []; saltati = 0
    for i in range(ns):
        r = un_campione(K, c, rng, Lmax, Lgrid, controlla=(i == 0))
        if r is None: saltati += 1
        else: out.append(r)
    return dict(K=K, c=c, c_dispari=int((c[0] + c[1]) & 1), campioni=out, saltati=saltati)

if __name__ == "__main__":
    import multiprocessing as mp
    per = int(sys.argv[1]); ns = int(sys.argv[2]); seed = int(sys.argv[3]); nproc = int(sys.argv[4]); out = sys.argv[5]
    Ks = [int(v) for v in sys.argv[6].split(",")]; Lmax = int(sys.argv[7])
    Lgrid = [6, 12, 18, 24, 30, 36, 42, 48, 54, 60]
    t0 = time.time(); st = sample_states(seed, Ks, per)
    print("states:", len(st), flush=True)
    with mp.Pool(nproc) as pool:
        res = []
        for i, r in enumerate(pool.imap_unordered(lavoro, [(K, c, seed * 100003 + i, ns, Lmax, Lgrid) for i, (K, c) in enumerate(st)])):
            res.append(r)
            if (i + 1) % 20 == 0 or i + 1 == len(st):
                print(i + 1, "states done,", round(time.time() - t0, 1), "s", flush=True)
                try: pickle.dump(res, open(out, "wb"))
                except Exception as e: print("saving failed:", e)
    print("end", round(time.time() - t0, 1), "s")
'''
open(C + "/concilio_lungo.py", "w").write(src)
sys.path.insert(0, C)
spec = importlib.util.spec_from_file_location("concilio_lungo", C + "/concilio_lungo.py"); cl = importlib.util.module_from_spec(spec); spec.loader.exec_module(cl)
import random
# comparison with the exact enumeration: same state K=5, c=(-1,-3), L = 6, 12, 18
rng = random.Random(7); t0 = time.time(); hs = {6: [], 12: [], 18: [], 24: [], 36: [], 48: [], 60: []}; ss = {L: [] for L in hs}; cc = {L: [] for L in hs}; salt = 0
for i in range(300):
    r = cl.un_campione(5, (-1, -3), rng, 60, list(hs), controlla=True)
    if r is None: salt += 1; continue
    for L in hs: hs[L].append(r[L][0]); cc[L].append(r[L][1]); ss[L].append(r[L][2])
print("300 samples in", round(time.time() - t0, 1), "s; skipped", salt)
for L in hs:
    a = np.array(hs[L]); print("L", L, "H(u1 | two schedules) =", round(a.mean(), 3), "+-", round(a.std() / np.sqrt(a.size), 3),
        " log2(no. compatible) =", round(np.mean(cc[L]), 2), " H(u1 | schedules, other units) =", round(np.mean(ss[L]), 3))
print("exact enumeration, same state: L=6 0.875, L=12 0.492, L=18 0.374; given also the other units (L=18) 0.051")

# ── cell 4 · run_nagv26x8vqw4rc3exn1xpkga9a · succeeded ─────────────────────────────────────────────
import os, subprocess, sys, time, pickle, numpy as np
W = os.environ["CS_WORKDIR"]; C = W + "/.cache"
t0 = time.time()
p = subprocess.run([sys.executable, C + "/concilio_lungo.py", "40", "50", "77", "4", C + "/concilio_lungo.pkl", "3,4,5,6,7,8", "60"],
                   capture_output=True, text=True)
print(p.stdout[-600:]); print("stderr:", p.stderr[-1200:]); print("exit code", p.returncode, round(time.time() - t0, 1), "s")

# ---------- test 1: exact enumeration, n = 20, T = 18 ----------
R = pickle.load(open(C + "/concilio_n20.pkl", "rb"))
print("\nTEST 1. Exact enumeration: %d states, n = %d (2^%d classes each), T = %d steps" % (len(R), R[0]["n"], R[0]["n"], R[0]["T"]))
def m(key, sel=None):
    v = np.array([r[key] for r in R if sel is None or sel(r)]); return v.mean(), v.std() / np.sqrt(v.size), v.size
for key in ["H_Sb", "H_So", "H_SbSo", "H_SbUb", "H_tutto", "H_Ub_dato_So", "H_Ub_dato_So_M", "H_Sb_dato_So_M", "H_Ub_dato_Sb_So"]:
    a, e, n_ = m(key); print("  %-18s mean %.3f +- %.3f  (%d states)" % (key, a, e, n_))
inf = np.array([r["H_Sb"] + r["H_So"] - r["H_SbSo"] for r in R]); print("  mutual information between the two schedules: %.3f +- %.3f bits over 18 steps" % (inf.mean(), inf.std() / np.sqrt(inf.size)))
print("  by level K: I(Sb;So), H(Ub|Sb,So)")
for K in sorted({r["K"] for r in R}):
    s = [r for r in R if r["K"] == K]
    print("   K=%d  I = %.3f   H(Ub|Sb,So) = %.3f   (%d states)" % (K, np.mean([r["H_Sb"] + r["H_So"] - r["H_SbSo"] for r in s]), np.mean([r["H_Ub_dato_Sb_So"] for r in s]), len(s)))
print("  first unit of b (b odd at time 0), in bits out of 2; A = given the schedule of o; B = + mask; C = + schedule of b")
Ls = [L for L, _ in R[0]["curve"]["A"]]
for nome, sel in [("o odd as well (c even)", lambda r: r["c_dispari"] == 0), ("o even (c odd)", lambda r: r["c_dispari"] == 1)]:
    s = [r for r in R if sel(r)]
    print("   event:", nome, "-", len(s), "states")
    print("     L  " + " ".join("%6d" % L for L in Ls))
    for nm in "ABC":
        arr = np.array([[h for _, h in r["curve"][nm]] for r in s]); print("     %s  " % nm + " ".join("%6.3f" % v for v in arr.mean(0)))
    arr = np.array([[h for _, h in r["curve"]["C"]] for r in s]); print("     error of C at L=18: %.3f" % (arr[:, -1].std() / np.sqrt(len(s))))
    v = np.array([r["H_u1_dato_Sb_So_altre"] for r in s]); print("     given the two schedules and the other units of b (L=18): %.4f +- %.4f" % (v.mean(), v.std() / np.sqrt(v.size)))
# exact values expected for curve A
sA0 = [r["curve"]["A"][-1][1] for r in R if r["c_dispari"] == 0]; sA1 = [r["curve"]["A"][-1][1] for r in R if r["c_dispari"] == 1]
print("  curve A at L=18: c even min %.4f max %.4f ; c odd min %.4f max %.4f mean %.4f" % (min(sA0), max(sA0), min(sA1), max(sA1), np.mean(sA1)))

# ---------- test 2: long horizons ----------
Q = pickle.load(open(C + "/concilio_lungo.pkl", "rb"))
ns = sum(len(q["campioni"]) for q in Q); sal = sum(q["saltati"] for q in Q)
print("\nTEST 2. Long horizons: %d states, %d samples, %d skipped because of too many candidates" % (len(Q), ns, sal))
Lg = [6, 12, 18, 24, 30, 36, 42, 48, 54, 60]
def tab(sel, titolo):
    S = [c_ for q in Q if sel(q) for c_ in q["campioni"]]
    print("  " + titolo + " (%d samples)" % len(S)); print("     L                    " + " ".join("%6d" % L for L in Lg))
    for i, nm in enumerate(["H(u1 | two sched.)    ", "log2(no. compatible)  ", "H(u1 | sch., oth. un.)"]):
        a = np.array([[c_[L][i] for L in Lg] for c_ in S]); print("     " + nm + " ".join("%6.3f" % v for v in a.mean(0)))
        if i == 0: print("     error                 " + " ".join("%6.3f" % v for v in a.std(0) / np.sqrt(len(S))))
    return S
tab(lambda q: q["c_dispari"] == 0, "event with o odd (c even)")
tab(lambda q: q["c_dispari"] == 1, "event with o even (c odd)")
for K in sorted({q["K"] for q in Q}): tab(lambda q, K=K: q["K"] == K, "starting level K = %d" % K)

# ── cell 5 · run_827sy4y733vjybb6xcq2yxn5a0 · succeeded ─────────────────────────────────────────────
import os, sys, time, pickle, random, importlib.util, math, numpy as np
W = os.environ["CS_WORKDIR"]; C = W + "/.cache"; sys.path.insert(0, C)
def carica(nome):
    spec = importlib.util.spec_from_file_location(nome, C + "/" + nome + ".py"); mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod); return mod
ce = carica("concilio_enum"); cl = carica("concilio_lungo")
R = pickle.load(open(C + "/concilio_n20.pkl", "rb")); Q = pickle.load(open(C + "/concilio_lungo.pkl", "rb"))
# 1) sampled states: time, size of c, divisibility by 3
t0 = time.perf_counter(); st = ce.sample_states(2026, [3, 4, 5, 6, 7, 8], 20); dt = time.perf_counter() - t0
print("sampling of %d states: %.3f s; equal to those used in test 1: %s" % (len(st), dt, sorted(st) == sorted((r["K"], r["c"]) for r in R)))
for nome, S in [("test 1", [(r["K"], r["c"]) for r in R]), ("test 2", [(q["K"], q["c"]) for q in Q])]:
    rap = np.array([math.hypot(*c) / 3**K for K, c in S]); d3 = sum(1 for K, c in S if c[0] % 3 == 0 and c[1] % 3 == 0)
    print("  %s: %d states, |c|/3^K quartiles %.3f %.3f %.3f, c divisible by 3: %d, distinct states: %d" % (nome, len(S), *np.quantile(rap, [.25, .5, .75]), d3, len(set(S))))
# direct check of a state: a true pair z, z+1 that goes through (K, c)? (the relation o = 3^K b + c holds by construction; here I only check the rule 3z+u divisible by pi^3 in the vectorized simulator)
a = np.arange(-40, 41); A, B = np.meshgrid(a, a); A = A.ravel().astype(np.int64); B = B.ravel().astype(np.int64)
a2, b2, f2, io, co = ce.step(A, B, np.zeros(A.size, np.int8))
ok = True
for x, y, o_, c_ in zip(A.tolist(), B.tolist(), io.tolist(), co.tolist()):
    if (x + y) & 1:
        u = ce.unit(x, y); ok &= o_ and [(1, 0), (-1, 0), (0, 1), (0, -1)][c_] == u
        z = complex(3 * x + u[0], 3 * y + u[1]) / (1 + 1j) ** 3; ok &= abs(z.real - round(z.real)) < 1e-9 and abs(z.imag - round(z.imag)) < 1e-9
    else: ok &= not o_
print("vectorized step equal to the direct simulator on 6561 points, 3z+u divisible by pi^3:", bool(ok))
# 2) the two methods on the SAME states (exact test 1 against the pruned search, 200 samples per state, L = 6, 12, 18)
t0 = time.time(); righe = []
for i, r in enumerate(R):
    rng = random.Random(9000 + i); hs = {6: [], 12: [], 18: []}; ss = []
    for _ in range(200):
        s = cl.un_campione(r["K"], r["c"], rng, 18, [6, 12, 18])
        for L in hs: hs[L].append(s[L][0])
        ss.append(s[18][2])
    ex = dict(r["curve"]["C"])
    righe.append((r["c_dispari"], [np.mean(hs[L]) for L in (6, 12, 18)], [ex[L] for L in (6, 12, 18)], [np.std(hs[L]) / np.sqrt(200) for L in (6, 12, 18)], np.mean(ss), r["H_u1_dato_Sb_So_altre"]))
print("comparison in %.0f s" % (time.time() - t0))
for tipo, nome in [(0, "c even"), (1, "c odd")]:
    S = [x for x in righe if x[0] == tipo]
    mc = np.array([x[1] for x in S]); ex = np.array([x[2] for x in S]); se = np.array([x[3] for x in S])
    z = (mc - ex) / np.maximum(se, 1e-9)
    print("  %s (%d states): exact mean %s ; search mean %s ; mean difference %s ; expected error of the difference %s" % (nome, len(S),
          np.round(ex.mean(0), 3), np.round(mc.mean(0), 3), np.round((mc - ex).mean(0), 4), np.round(np.sqrt((se**2).sum(0)) / len(S), 4)))
    print("     largest difference per state, in standard errors:", np.round(np.abs(z[se > 1e-6]).max(), 2), "; given also the other units (L=18): exact %.4f search %.4f" % (np.mean([x[5] for x in S]), np.mean([x[4] for x in S])))
# 3) how much the 52 skipped samples weigh
print("skipped samples by type:", sum(q["saltati"] for q in Q if q["c_dispari"] == 0), sum(q["saltati"] for q in Q if q["c_dispari"] == 1), "by K:", {K: sum(q["saltati"] for q in Q if q["K"] == K) for K in range(3, 9)})
# 4) slope of log2(no. compatible) between L = 30 and L = 60, by level
for K in range(3, 9):
    S = [c_ for q in Q if q["K"] == K for c_ in q["campioni"]]
    a30 = np.mean([c_[30][1] for c_ in S]); a60 = np.mean([c_[60][1] for c_ in S]); print("  K=%d: log2(no. compatible) grows by %.3f bits per step between 30 and 60 steps" % (K, (a60 - a30) / 30))
S = [c_ for q in Q for c_ in q["campioni"]]; print("  all: %.4f bits per step; samples %d" % ((np.mean([c_[60][1] for c_ in S]) - np.mean([c_[30][1] for c_ in S])) / 30, len(S)))

