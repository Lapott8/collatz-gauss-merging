#!/usr/bin/env python3
# Claude Science — the python cells of one conversation, exported 2026-12-30 11:20 UTC
# assembled by Claude Science from its record of each cell (the cell's code as read back after it ran) — the code that RAN, nothing re-derived but for ACCOUNT-ID-REMOVED, which stands for an account's folder in a path, and for a cell marked kept, which stands indented inside try/except and ends with the statement that failed; run it top to bottom in one interpreter
# In this repository the comments and the printed text are translated from Italian into English; the statements are unchanged.

# ── cell 1 · run_f1y0why92qwn33fak2jk910k9v · succeeded ─────────────────────────────────────────────
import os, pickle, random, time, math
C = os.environ["CS_WORKDIR"] + "/.cache/"

def odd(a, b): return (a + b) & 1
def unit(a, b):
    # unit congruent to z modulo pi^3 (z odd)
    if a & 1:
        return (1, 0) if ((a & 3) == 1) == ((b & 3) == 0) else (-1, 0)
    return (0, 1) if ((b & 3) == 1) == ((a & 3) == 0) else (0, -1)
def divpi(a, b): return ((a + b) >> 1, (b - a) >> 1)

# check of the rule: 3z+u divisible by pi^3 on all small odd points
for a in range(-9, 10):
    for b in range(-9, 10):
        if odd(a, b):
            ua, ub = unit(a, b); p, q = 3 * a + ua, 3 * b + ub
            for _ in range(3):
                assert (p + q) % 2 == 0; p, q = divpi(p, q)
print("rule checked on 180 odd points")

def pair(rng, bits=200, TMAX=1024, trace=False, cnt=None):
    """x = z, y = z+1. At each step: if the point is in a forced division it divides; otherwise even -> z/pi, odd -> (3z+u)/pi then 2 forced divisions.
    Common free time: neither point is in a forced division. Level = odd steps of y minus odd steps of x."""
    xa = rng.getrandbits(bits) - (1 << (bits - 1)); xb = rng.getrandbits(bits) - (1 << (bits - 1))
    ya, yb = xa + 1, xb
    fx = fy = 0; k = 0; tr = []
    for t in range(TMAX):
        if xa == ya and xb == yb and fx == fy and k == 0:
            return t, tr
        if fx == 0 and fy == 0:
            ox, oy = odd(xa, xb), odd(ya, yb)
            diff = ox != oy
            if cnt is not None:
                c = cnt.setdefault(abs(k), [0, 0]); c[0] += 1; c[1] += diff
            if trace: tr.append((t, k, diff))
        if fx: xa, xb = divpi(xa, xb); fx -= 1
        elif odd(xa, xb):
            u = unit(xa, xb); xa, xb = divpi(3 * xa + u[0], 3 * xb + u[1]); fx = 2; k -= 1
        else: xa, xb = divpi(xa, xb)
        if fy: ya, yb = divpi(ya, yb); fy -= 1
        elif odd(ya, yb):
            u = unit(ya, yb); ya, yb = divpi(3 * ya + u[0], 3 * yb + u[1]); fy = 2; k += 1
        else: ya, yb = divpi(ya, yb)
        if trace: tr.append((t + 1, k, None))
    return None, tr

t0 = time.time(); rng = random.Random(20261230); cnt = {}; nf = 0; NP = 20000
for i in range(NP):
    tf, _ = pair(rng, cnt=cnt); nf += tf is not None
print(f"{NP} pairs in {time.time()-t0:.0f} s, merged within 1024 steps: {nf} ({nf/NP:.3f})")
old = pickle.load(open(C + "par_analisi.pkl", "rb"))
print("level | common free times | proportion with different parity (this simulation) ± err | value from 5.7 million pairs")
for k in sorted(cnt)[:11]:
    n, d = cnt[k]; p = d / n; se = math.sqrt(p * (1 - p) / n)
    ref = f"{(1 - old[k]['e']) / 2:.4f} ± {old[k]['e_se'] / 2:.4f}" if k in old else "-"
    print(f"{k} | {n} | {p:.4f} ± {se:.4f} | {ref}")

# example pair: merged between 150 and 350 steps, largest level at least 6
best = None
for seed in range(1, 4000):
    r = random.Random(seed); tf, tr = pair(r, trace=True)
    if tf is not None and 150 <= tf <= 350 and max(abs(k) for _, k, _ in tr) >= 6:
        best = (seed, tf, tr); break
seed, tf, tr = best
cf = [(t, k, d) for t, k, d in tr if d is not None]
print(f"example: seed {seed}, merging at step {tf}, common free times {len(cf)}, with different parity {sum(d for _,_,d in cf)}, largest level {max(abs(k) for _,k,_ in tr)}")
pickle.dump(dict(cnt=cnt, NP=NP, nf=nf, seed=seed, tf=tf, tr=tr), open(C + "moneta_sim.pkl", "wb"))

# ── cell 2 · run_5p7hhsrdp9xwqakpkv2ddnhnwj · succeeded ─────────────────────────────────────────────
import os, pickle, math, numpy as np
try:  # load Claude Science's figure helpers
    exec(open(os.environ["CS_PLUGINS"] + "/claude-science/skills/sci-core-figure-style/kernel.py", "rb").read())
except (KeyError, OSError):
    print("figure helpers not loaded")
    apply_figure_style = set_frame = panel_letter = goodness_arrow = check_figure = render_check = panel_crops = lambda *a, **k: {}
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator, FixedFormatter
C = os.environ["CS_WORKDIR"] + "/.cache/"
S = pickle.load(open(C + "moneta_sim.pkl", "rb")); old = pickle.load(open(C + "par_analisi.pkl", "rb"))
tr, tf, cnt = S["tr"], S["tf"], S["cnt"]

# numbers shown in the figure
lev = list(range(0, 10)); P = []; SE = []
n0, d0 = cnt[0]; P.append(d0 / n0); SE.append(math.sqrt(P[0] * (1 - P[0]) / n0))
for k in range(1, 10):
    P.append((1 - old[k]["e"]) / 2); SE.append(old[k]["e_se"] / 2)
P = np.array(P); SE = np.array(SE); DEV = np.abs(P - 0.5)
for k in lev: print(f"level {k}: proportion with different parity {100*P[k]:.2f}%, distance from 50%: {100*DEV[k]:.3f}% ± {100*SE[k]:.3f}%")
cf = [(t, k, d) for t, k, d in tr if d is not None]
print("example: steps", tf, "checks", len(cf), "different", sum(d for *_, d in cf), "equal", sum(not d for *_, d in cf))

apply_figure_style(sizes=(11, 10, 9))
BLU = "#1F5FA8"; ARA = "#C2571A"; GRI = "#6B6B6B"
fig = plt.figure(figsize=(9, 7.6), layout="constrained")
gs = fig.add_gridspec(2, 2, height_ratios=[1.15, 1])
ax = fig.add_subplot(gs[0, :]); bx = fig.add_subplot(gs[1, 0]); cx = fig.add_subplot(gs[1, 1])

# a: one pair
tt = [0] + [t for t, k, d in tr if d is None]; kk = [0] + [k for t, k, d in tr if d is None]
ax.step(tt, kk, where="post", color=GRI, lw=1.0, zorder=1)
td = [t for t, k, d in cf if d]; kd = [k for t, k, d in cf if d]
tu = [t for t, k, d in cf if not d]; ku = [k for t, k, d in cf if not d]
ax.scatter(td, kd, s=34, color=ARA, zorder=3, label=f"different parity: the pair moves ({len(td)} times)")
ax.scatter(tu, ku, s=34, facecolors="white", edgecolors=BLU, linewidths=1.4, marker="s", zorder=3, label=f"equal parity: it waits ({len(tu)} times)")
ax.axhline(0, color=GRI, lw=0.6, ls=":")
ax.annotate("merging", xy=(tf, 0), xytext=(tf - 4, max(kk) * 0.55 if max(kk) > 2 else min(kk) * 0.55), ha="right", arrowprops=dict(arrowstyle="->", color="black", lw=0.8))
ax.set_xlabel("Collatz steps"); ax.set_ylabel("Level difference between the two points")
ax.set_title(f"A true pair, z and z+1, followed until merging (step {tf})")
ax.margins(x=0.02, y=0.12)
ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.2), ncols=2)

# b: proportion by level
bx.bar(lev, 100 * P, color=ARA, width=0.7)
bx.axhline(50, color="black", lw=1.0, ls="--")
bx.text(9.45, 53, "fair coin: 50%", ha="right", va="bottom")
bx.set_ylim(0, 100); bx.set_xticks(lev); bx.set_yticks([0, 25, 50, 75, 100]); bx.set_yticklabels(["0%", "25%", "50%", "75%", "100%"])
bx.set_xlabel("Level (absolute value)"); bx.set_ylabel("Times with different parity")
bx.set_title("How often the parity is different")

# c: distance from 50% on a logarithmic scale
ok = DEV > 2 * SE
cx.errorbar(np.array(lev)[ok], 100 * DEV[ok], yerr=100 * SE[ok], fmt="o", color=ARA, ms=6, capsize=3, label="measurement ± error")
cx.scatter(np.array(lev)[~ok], 100 * (DEV[~ok] + 2 * SE[~ok]), marker="v", s=48, facecolors="white", edgecolors=ARA, linewidths=1.4, label="not distinguishable from 50%:\nit lies below this value")
cx.set_yscale("log"); cx.set_ylim(0.008, 100)
cx.yaxis.set_major_locator(FixedLocator([0.01, 0.1, 1, 10, 100])); cx.yaxis.set_major_formatter(FixedFormatter(["0,01%", "0,1%", "1%", "10%", "100%"]))
cx.yaxis.set_minor_formatter(matplotlib.ticker.NullFormatter())
cx.grid(axis="y", which="major", color="#DDDDDD", lw=0.6); cx.set_axisbelow(True)
cx.set_xticks(lev); cx.set_xlabel("Level (absolute value)"); cx.set_ylabel("Distance from 50%")
cx.set_title("How far from a fair coin")
cx.legend(loc="upper right")
for a, l in ((ax, "a"), (bx, "b"), (cx, "c")): panel_letter(a, l, dx=-0.1 if a is ax else -0.2)

# Shows: The coin of the factor 8: (a) step line, steps on the horizontal axis and level on the vertical one, for a pair z, z+1 merged at step 177, with 23 checks at different parity (filled circles) and 25 at equal parity (empty squares); (b) bars, proportion with different parity by level 0-9: 96.7% at 0, between 50.0% and 54.6% from 1 to 9; (c) points on a logarithmic scale, distance from 50%: from 46.7% at level 0 to 0.04% at level 7, not distinguishable from zero at 8 and 9.
# Methods:
# 1. Rule: z/π if z is divisible by π = 1+i, otherwise (3z+u)/π followed by two forced divisions; u is the unit congruent to z modulo π³.
# 2. Panel a: a pair z, z+1 with random z of 200 binary digits per part (seed 204), chosen as the first pair merged between 150 and 350 steps with largest level at least 6. Level = multiplications by 3 made by z+1 minus those made by z.
# 3. The symbols are the moments at which neither point is in a forced division: there we look whether the two points have different or equal parity.
# 4. Panels b and c, level 0: 20,000 random pairs followed for 1,024 steps (52,021 checks), binomial error.
# 5. Panels b and c, levels 1-9: 5,720,944 pairs followed for 1,024 steps (269 million checks); the error is the spread among four independent series.
# 6. In panel c an empty triangle marks the cases in which the distance from 50% is less than twice the error: it is drawn at the value distance + 2 errors.
fig.savefig("collatz_gauss_moneta.png")
check_figure(fig, "collatz_gauss_moneta.png", final_width_in=9, min_pt=8)
plt.close(fig)

