#!/usr/bin/env python3
# Claude Science — the python cells of one conversation, exported 2026-12-30 09:55 UTC
# assembled by Claude Science from its record of each cell (the cell's code as read back after it ran) — the code that RAN, nothing re-derived but for ACCOUNT-ID-REMOVED, which stands for an account's folder in a path, and for a cell marked kept, which stands indented inside try/except and ends with the statement that failed; run it top to bottom in one interpreter
# In this repository the comments and the printed text are translated from Italian into English; the statements are unchanged.

# ── cell 1 · run_2qd0m9y4wbwaqn7w5kbhjkz3cg · succeeded ─────────────────────────────────────────────
import pickle, os, numpy as np, math
W = os.environ.get("CS_WORKDIR", ".")
def load(n):
    p = os.path.join(W, ".cache", n)
    st = os.stat(p); print(n, st.st_size, "bytes")
    with open(p, "rb") as f: return pickle.load(f)
E = load("tao_eta_somma.pkl"); T = load("tao_taglia_somma.pkl")
print(type(E), (list(E.keys()) if isinstance(E, dict) else None))
HE = np.array(E["H"] if isinstance(E, dict) else E, dtype=np.int64)
HT = np.array(T["H"] if isinstance(T, dict) else T, dtype=np.int64)
print(HE.shape, HT.shape, {k: v for k, v in E.items() if k != "H"} if isinstance(E, dict) else "", {k: v for k, v in T.items() if k != "H"} if isinstance(T, dict) else "")
print("common free times:", HE.sum(), HT.sum())

def tv16(v64):
    # odd classes: bit 0 = 1; 16 classes mod pi^5 = bits 1..4
    odd = np.zeros(16)
    for c in range(64):
        if c & 1: odd[(c >> 1) & 15] += v64[c]
    n = odd.sum()
    if n == 0: return float("nan"), 0, float("nan")
    return 0.5 * np.abs(odd / n - 1 / 16).sum(), int(n), math.sqrt(15 / (2 * math.pi * n))
def podd(v64):
    o = sum(v64[c] for c in range(64) if c & 1); return o / v64.sum(), int(v64.sum())

print("\nTable by level (series by age):")
print("k  TV      TVx3^k  n_act      | old (128-255): TV  noise n | direct climbs: proportion TV")
for k in range(1, 9):
    tot = HE[k].sum(axis=(0, 1))
    tv, n, nz = tv16(tot)
    a_old = 8  # bit_length 8 <=> age 128..255
    tvo, no, nzo = tv16(HE[k][a_old].sum(axis=0))
    mono = HE[k][:, 1, :].sum(axis=0); tvm, nm, _ = tv16(mono)
    print(k, f"{tv:.4f} {tv*3**k:.2f} {n:>10} | {tvo:.4f} {nzo:.4f} {no:>9} | {nm/n if n else 0:.4f} {tvm:.3f}")
print("\nParity P(c odd | common free) - 1/2:")
for k in range(0, 9):
    p, n = podd(HE[k].sum(axis=(0, 1))); p2, n2 = podd(HT[k].sum(axis=(0, 1)))
    print(k, f"{p-0.5:+.4f} (n={n}, err {0.5/math.sqrt(n):.5f})   series by size {p2-0.5:+.4f}")

print("\nSeries by size: bands of |c| (bits of |c|^2 = a, |c| in [2^((a-1)/2), 2^(a/2)) )")
for k in (5, 6, 7, 8):
    tot_act = sum(tv16(HT[k][a].sum(axis=0))[1] for a in range(HT.shape[1]))
    print(f"level {k}, 3^k = {3**k}, active times {tot_act}")
    cum = 0
    for a in range(1, HT.shape[1]):
        tv, n, nz = tv16(HT[k][a].sum(axis=0))
        if n < 2000: 
            cum += n; continue
        lo, hi = 2 ** ((a - 1) / 2), 2 ** (a / 2)
        print(f"  a={a:2d} |c| {lo:8.1f}-{hi:8.1f} = {lo/3**k:.3f}-{hi/3**k:.3f} x3^k  proportion {n/tot_act:.4f} cumulative_below {cum/tot_act:.4f}  TV {tv:.4f} noise {nz:.4f}")
        cum += n

# ── added by Claude Science, not run in the chat ──
# These cells ran in separate Python sessions. Each __variables__ call simulates a session switch by saving, clearing or restoring variables (keep and back are cell numbers).
# If you re-run this file, the working directory, global random seeds, open figures and library settings will still carry over between cells.
def __variables__(keep, names, back, saved={}):
    now = __import__("sys")._getframe(1).f_locals
    if keep:
        saved[keep] = {**now}
    for n in names.split():
        now.pop(n, None)
    now.update({**saved.pop(back, {}), **now})

# ── A separate Python from here: the variables above aren't in it ──
__variables__(keep=0, names="E T W _ a k n p", back=0)

# ── cell 2 · run_g71zsft17tq4wm1qx1phqd0kcx · succeeded ─────────────────────────────────────────────
import numpy as np, math, os, pickle, time
W = os.environ.get("CS_WORKDIR", ".")
os.makedirs(os.path.join(W, ".cache"), exist_ok=True)
t0 = time.time()

def setup(n):
    """N = 3^n, L = order of pi modulo 3^n, p[l] = pi^(-l) mod N (real and imaginary parts)."""
    N = 3 ** n; L = 8 * 3 ** (n - 1)
    inv2 = (N + 1) // 2
    pr = np.zeros(L, dtype=np.int64); pi_ = np.zeros(L, dtype=np.int64)
    pr[0] = 1
    # pi^-1 = (1 - i)/2
    br, bi = inv2 % N, (-inv2) % N
    m = 1
    while m < L:
        k = min(m, L - m)
        pr[m:m + k] = (pr[:k] * br - pi_[:k] * bi) % N
        pi_[m:m + k] = (pr[:k] * bi + pi_[:k] * br) % N
        br, bi = (br * br - bi * bi) % N, (2 * br * bi) % N
        m *= 2
    # check: pi^-L = 1
    lr = (pr[-1] * inv2 + pi_[-1] * inv2) % N; li = (pi_[-1] * inv2 - pr[-1] * inv2) % N
    assert (lr, li) == (1, 0), (lr, li)
    return N, L, pr, pi_

def orbit(n, xr, xi, st, absf=False):
    """V[l] = E prod_{j=1..n} F(xi * 3^(j-1) * pi^-(l + a_1+...+a_j) / 3^n), a = 3 + geometric.
    V[l] is the Fourier coefficient at the frequency xi*pi^-l. With absf: product of the |F|."""
    N, L, pr, pi_, FK = st
    wr0 = (xr * pr - xi * pi_) % N; wi0 = (xr * pi_ + xi * pr) % N
    V = np.ones(L)
    for j in range(n, 0, -1):
        s = 3 ** (j - 1)
        F = 0.5 * (np.cos(2 * np.pi * ((wr0 * s) % N) / N) + np.cos(2 * np.pi * ((wi0 * s) % N) / N))
        if absf: F = np.abs(F)
        Wc = np.fft.irfft(np.fft.rfft(F * V) * FK, L)
        V = np.roll(Wc, -3)
    return V

def state(n):
    N, L, pr, pi_ = setup(n)
    K = 0.5 ** (np.arange(L) + 1.0)
    return N, L, pr, pi_, np.conj(np.fft.rfft(K))

def powmod_g(br, bi, e, N):
    rr, ri = 1, 0
    while e:
        if e & 1: rr, ri = (rr * br - ri * bi) % N, (rr * bi + ri * br) % N
        br, bi = (br * br - bi * bi) % N, (2 * br * bi) % N
        e >>= 1
    return rr, ri

res = {}
print("n   N        frequencies  max|S|        max E prod|F|   (max over ALL the frequencies not divisible by 3)")
for n in range(1, 9):
    st = state(n); N, L = st[0], st[1]
    mS = 0.0; mT = 0.0
    seen = 0
    for t in range(3 ** (n - 1)):
        xr, xi = powmod_g(1, 3, t, N)
        V = orbit(n, xr, xi, st); T = orbit(n, xr, xi, st, absf=True)
        mS = max(mS, np.abs(V).max()); mT = max(mT, T.max()); seen += L
    res[n] = (N, seen, mS, mT, "tutte")
    print(f"{n:2d} {N:8d} {seen:10d} {mS:.3e}   {mT:.3e}   [{time.time()-t0:.0f} s]", flush=True)
with open(os.path.join(W, ".cache", "tao_fourier.pkl"), "wb") as f: pickle.dump(res, f)

rng = np.random.default_rng(20261230)
print("\nn   N        frequencies  max|S|        max E prod|F|   (sample: 12 orbits of frequencies, the whole of each orbit)")
for n in range(9, 14):
    st = state(n); N, L = st[0], st[1]
    mS = 0.0; mT = 0.0; seen = 0
    ts = [0] + [int(x) for x in rng.integers(1, 3 ** (n - 1), size=11)]
    for t in ts:
        xr, xi = powmod_g(1, 3, t, N)
        V = orbit(n, xr, xi, st); T = orbit(n, xr, xi, st, absf=True)
        mS = max(mS, np.abs(V).max()); mT = max(mT, T.max()); seen += L
    res[n] = (N, seen, mS, mT, "campione")
    print(f"{n:2d} {N:8d} {seen:10d} {mS:.3e}   {mT:.3e}   [{time.time()-t0:.0f} s]", flush=True)
with open(os.path.join(W, ".cache", "tao_fourier.pkl"), "wb") as f: pickle.dump(res, f)

# --- comparison with true orbits: n = 3, random odd z, three Syracuse steps, z_3 mod 27
def syr_step(a, b):
    s = np.where((a + b) % 4 == 1, 1, -1)
    aodd = (a % 2 != 0)
    ur = np.where(aodd, s, 0); ui = np.where(aodd, 0, s)
    a, b = 3 * a + ur, 3 * b + ui
    val = np.zeros(a.shape, dtype=np.int64)
    while True:
        ev = ((a + b) % 2 == 0)
        if not ev.any(): break
        na = np.where(ev, (a + b) // 2, a); nb = np.where(ev, (b - a) // 2, b)
        a, b = na, nb; val += ev
    return a, b, val
M = 2_000_000
a = rng.integers(-2 ** 36, 2 ** 36, size=M, dtype=np.int64); b = rng.integers(-2 ** 36, 2 ** 36, size=M, dtype=np.int64)
keep = ((a + b) % 2 != 0); a, b = a[keep], b[keep]
vals = []
for _ in range(3):
    a, b, v = syr_step(a, b); vals.append(v)
print("\nTrue orbits:", a.size, "odd starting points; divisions per step: mean", [round(float(v.mean()), 4) for v in vals],
      "; minimum", [int(v.min()) for v in vals], "; proportion with exactly 3:", round(float((vals[0] == 3).mean()), 4))
n = 3; st = state(n); N = st[0]
for (xr, xi) in [(1, 0), (1, 3), (2, 5), (4, 9)]:
    V = orbit(n, xr, xi, st)
    ph = 2 * np.pi * ((xr * a - xi * b) % N) / N
    emp = np.cos(ph).mean(); empi = np.sin(ph).mean()
    print(f"  frequency {xr}+{xi}i: exact {V[0]:+.5f}   true orbits {emp:+.5f} (imaginary part {empi:+.5f}), statistical error {1/math.sqrt(2*a.size):.5f}")

# --- triangle structure of the black set (Lemma 7.4 adapted), n = 10, frequency 1
n = 10; N, L, pr, pi_ = setup(n)
def cen(x): return ((x + N // 2) % N - N // 2) / N
D = np.zeros((n + 1, L))
for j in range(1, n + 1):
    s = 3 ** (j - 1)
    # theta(j,l) = 3^(j-1) * pi^(-l+1) / 3^n : index l-1
    wr = np.roll((pr * s) % N, 1); wi = np.roll((pi_ * s) % N, 1)
    D[j] = np.hypot(cen(wr), cen(wi))
l3, l2 = math.log(3), 0.5 * math.log(2)
for eps in (0.01, 0.003):
    B = D <= eps; B[0] = False
    pts = np.argwhere(B)
    tri = {}
    for j, l in pts:
        ls = l
        while B[j, (ls + 1) % L]: ls += 1
        js = j
        while js > 1 and B[js - 1, ls % L]: js -= 1
        tri.setdefault((int(js), int(ls % L)), set()).add((int(j), int(l)))
    bad = 0; sizes = []
    for (js, ls), S in tri.items():
        s_ = math.log(eps / D[js, ls]); sizes.append(s_)
        T = set()
        for j in range(js, n + 1):
            h = (s_ - (j - js) * l3) / l2
            if h < 0: break
            for d in range(0, int(math.floor(h + 1e-12)) + 1): T.add((j, (ls - d) % L))
        if T != S: bad += 1
    # smallest distance between different triangles
    owner = {}
    for key, S in tri.items():
        for q in S: owner[q] = key
    R = 12; mind = 1e9
    for (j, l), key in owner.items():
        for dj in range(-R, R + 1):
            jj = j + dj
            if jj < 1 or jj > n: continue
            for dl in range(-R, R + 1):
                q = (jj, (l + dl) % L)
                if q in owner and owner[q] != key:
                    mind = min(mind, math.hypot(dj, dl))
    print(f"\neps = {eps}: black points {len(pts)}, triangles {len(tri)}, triangles that do NOT match the predicted shape: {bad}; "
          f"largest size s = {max(sizes):.2f}; points in the largest triangle {max(len(S) for S in tri.values())}; "
          f"largest black j {pts[:,0].max()} (predicted bound n - log(1/(3 eps))/log 3 = {n - math.log(1/(3*eps))/l3:.2f}); "
          f"smallest distance between different triangles {mind if mind < 1e8 else '> ' + str(R)} (the lemma guarantees {0.1*math.log(1/eps):.2f})")
print(f"\nend [{time.time()-t0:.0f} s]")

# ── A separate Python from here: the variables above aren't in it ──
__variables__(keep=0, names="L M N V _ a b f j k l n orbit ph pi_ pr rng s setup syr_step t xi xr", back=0)

# ── cell 3 · run_n4bjm8y94aea4g5c9b5fk1zdf8 · succeeded ─────────────────────────────────────────────
import numpy as np, math
def setup(n):
    N = 3 ** n; L = 8 * 3 ** (n - 1); inv2 = (N + 1) // 2
    pr = np.zeros(L, dtype=np.int64); pi_ = np.zeros(L, dtype=np.int64); pr[0] = 1
    br, bi = inv2 % N, (-inv2) % N
    for l in range(1, L):
        pr[l] = (pr[l-1] * br - pi_[l-1] * bi) % N; pi_[l] = (pr[l-1] * bi + pi_[l-1] * br) % N
    return N, L, pr, pi_
def orbit(n, xr, xi, N, L, pr, pi_):
    K = 0.5 ** (np.arange(L) + 1.0); K = K / (1 - 0.5 ** L)   # geometric sum wrapped around the cycle
    FK = np.conj(np.fft.rfft(K))
    wr0 = (xr * pr - xi * pi_) % N; wi0 = (xr * pi_ + xi * pr) % N
    V = np.ones(L)
    for j in range(n, 0, -1):
        s = 3 ** (j - 1)
        F = 0.5 * (np.cos(2 * np.pi * ((wr0 * s) % N) / N) + np.cos(2 * np.pi * ((wi0 * s) % N) / N))
        V = np.roll(np.fft.irfft(np.fft.rfft(F * V) * FK, L), -3)
    return V, wr0, wi0
def powg(br, bi, e, N):
    rr, ri = 1, 0
    for _ in range(e): rr, ri = (rr * br - ri * bi) % N, (rr * bi + ri * br) % N
    return rr, ri
def syr_step(a, b):
    s = np.where((a + b) % 4 == 1, 1, -1); aodd = (a % 2 != 0)
    a, b = 3 * a + np.where(aodd, s, 0), 3 * b + np.where(aodd, 0, s)
    while True:
        ev = ((a + b) % 2 == 0)
        if not ev.any(): break
        a, b = np.where(ev, (a + b) // 2, a), np.where(ev, (b - a) // 2, b)
    return a, b
rng = np.random.default_rng(7)
M = 6_000_000
a0 = rng.integers(-2 ** 34, 2 ** 34, size=M, dtype=np.int64); b0 = rng.integers(-2 ** 34, 2 ** 34, size=M, dtype=np.int64)
k = ((a0 + b0) % 2 != 0); a0, b0 = a0[k], b0[k]
print("odd starting points:", a0.size, " statistical error of a mean:", round(1 / math.sqrt(2 * a0.size), 5))
a, b = a0.copy(), b0.copy()
for n in (1, 2, 3, 4):
    a, b = syr_step(a, b)
    N, L, pr, pi_ = setup(n)
    best = (0, None)
    for t in range(3 ** (n - 1)):
        xr, xi = powg(1, 3, t, N)
        V, wr0, wi0 = orbit(n, xr, xi, N, L, pr, pi_)
        l = int(np.argmax(np.abs(V)))
        if abs(V[l]) > best[0]: best = (abs(V[l]), (int(wr0[l]), int(wi0[l]), float(V[l])))
    fr, fi, ex = best[1]
    ph = 2 * np.pi * ((fr * a - fi * b) % N) / N
    print(f"n = {n}: worst frequency {fr}+{fi}i mod {N}: exact {ex:+.5f}   true orbits {np.cos(ph).mean():+.5f} (imaginary part {np.sin(ph).mean():+.5f})")

