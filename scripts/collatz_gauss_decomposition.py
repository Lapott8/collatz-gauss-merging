#!/usr/bin/env python3
# Claude Science — the python cells of one conversation, exported 2026-12-30 10:40 UTC
# assembled by Claude Science from its record of each cell (the cell's code as read back after it ran) — the code that RAN, nothing re-derived but for ACCOUNT-ID-REMOVED, which stands for an account's folder in a path, and for a cell marked kept, which stands indented inside try/except and ends with the statement that failed; run it top to bottom in one interpreter
# In this repository the comments and the printed text are translated from Italian into English; the statements are unchanged.

# ── cell 1 · run_66ztpbx2ct6t7m852tb3ep37nq · succeeded ─────────────────────────────────────────────
import os, sys, time, pickle, subprocess, math
wd = os.environ.get("CS_WORKDIR", ".")
cache = wd + "/.cache"; os.makedirs(cache, exist_ok=True)
SIM = r'''
# Pair (base b, other o = 3^k*b + c) with lazy digits, as in tao_eta_sim.py, plus the two backward sums:
# Wb = b_t - 3^m z/pi^t, Wo = o_t - 3^m' z/pi^t (starts from d). One has c = Wo - 3^k*Wb.
# At the common free times, levels 1..KM: tau = fractional part of Wo, n_y = floor(Wo), n_x = n_y - c = floor(3^k Wb).
# For each cell of tau (NB x NB): count, sum of chi(n_y), of chi(n_x), of chi(c), with chi(n) = (-1)^(Re n + Im n).
import sys, random, pickle, math
PIP=[(1,0)]
for j in range(12):
    r,i=PIP[-1]; PIP.append((r-i,r+i))
P3=[3**j for j in range(2000)]
IPI=1/(1+1j)
def divpi(r,i): return (r+i)//2,(i-r)//2
def unit(r,i):
    s=1 if (r+i)%4==1 else -1
    return (s,0) if r%2 else (0,s)
def canon(r,i,m):
    a=b=0
    for j in range(m):
        if (r+i)&1:
            r-=1; a+=PIP[j][0]; b+=PIP[j][1]
        r,i=(r+i)//2,(i-r)//2
    return a,b
def run(seed,npairs,TMAX,d=(1,0),KM=9,NB=64,check=0):
    rnd=random.Random(seed); gb=rnd.getrandbits; fl=math.floor
    H=[[0]*(NB*NB*4) for _ in range(KM+1)]
    nfus=0; maxerr=0.0; nrec=0
    for ip in range(npairs):
        br=bi=0; m=0; pb=po=0; k=0; cr,ci=d; Wb=0j; Wo=complex(d[0],d[1])
        for t in range(TMAX):
            if k==0 and cr==0 and ci==0:
                nfus+=1; break
            while m<3:
                if gb(1): br+=PIP[m][0]; bi+=PIP[m][1]
                m+=1
            p3=P3[k]; orr=p3*br+cr; oi=p3*bi+ci
            if pb==0 and po==0 and 1<=k<=KM:
                wr=Wo.real; wi=Wo.imag; fr=fl(wr); fi=fl(wi)
                yp=(fr+fi)&1; cp=(cr+ci)&1; xp=yp^cp
                a=int((wr-fr)*NB); b=int((wi-fi)*NB)
                if a>=NB: a=NB-1
                if b>=NB: b=NB-1
                ix=(a*NB+b)*4; Hk=H[k]
                Hk[ix]+=1; Hk[ix+1]+=1-2*yp; Hk[ix+2]+=1-2*xp; Hk[ix+3]+=1-2*cp
                nrec+=1
                if ip<check:
                    e=abs(complex(cr,ci)-(Wo-p3*Wb))
                    if e>maxerr: maxerr=e
            if pb>0:
                nb=divpi(br,bi); pb-=1; bo=False
            elif (br+bi)&1:
                ub=unit(br,bi); nb=divpi(3*br+ub[0],3*bi+ub[1]); pb=2; bo=True
            else:
                nb=divpi(br,bi); bo=False
            if po>0:
                po-=1; oo=False
            elif (orr+oi)&1:
                uo=unit(orr,oi); po=2; oo=True
            else:
                oo=False
            m-=1
            Wb=(3*Wb+complex(ub[0],ub[1]))*IPI if bo else Wb*IPI
            Wo=(3*Wo+complex(uo[0],uo[1]))*IPI if oo else Wo*IPI
            if not bo and not oo:
                cr,ci=divpi(cr,ci); br,bi=canon(nb[0],nb[1],m)
            elif not bo and oo:
                cr,ci=divpi(3*cr+uo[0],3*ci+uo[1]); k+=1; br,bi=canon(nb[0],nb[1],m)
            elif bo and not oo:
                if k>=1:
                    q=P3[k-1]; cr,ci=divpi(cr-q*ub[0],ci-q*ub[1]); k-=1; br,bi=canon(nb[0],nb[1],m)
                else:
                    cr,ci=divpi(ub[0]-3*cr,ub[1]-3*ci); k=1
                    nb=divpi(orr,oi); br,bi=canon(nb[0],nb[1],m); pb,po=po,pb; Wb,Wo=Wo,Wb
            else:
                cr,ci=divpi(3*cr+uo[0]-p3*ub[0],3*ci+uo[1]-p3*ub[1]); br,bi=canon(nb[0],nb[1],m)
    return dict(H=H,npairs=npairs,TMAX=TMAX,d=d,nfus=nfus,maxerr=maxerr,nrec=nrec,KM=KM,NB=NB)
if __name__=="__main__":
    seed=int(sys.argv[1]); npairs=int(sys.argv[2]); TMAX=int(sys.argv[3]); out=sys.argv[4]
    pickle.dump(run(seed,npairs,TMAX),open(out,"wb"))
'''
open(cache + "/par_sim.py", "w").write(SIM)
sys.path.insert(0, cache)
import importlib, par_sim; importlib.reload(par_sim)
t0 = time.time(); r = par_sim.run(1, 20000, 1024, check=20000); dt = time.time() - t0
print(f"test: 20000 pairs in {dt:.1f} s, common free times recorded {r['nrec']}, merged {r['nfus']}, largest |c - (Wo - 3^k Wb)| = {r['maxerr']:.2e}")
NP = int(min(2_000_000, 20000 * 560 / dt)); print("pairs per process:", NP, flush=True)
procs = []
for s in range(4):
    out = f"{cache}/par_{s}.pkl"
    if os.path.exists(out): os.remove(out)
    procs.append(subprocess.Popen([sys.executable, cache + "/par_sim.py", str(7100 + s), str(NP), "1024", out]))
for p in procs: p.wait()
print(f"finished in {time.time()-t0:.0f} s; exit codes", [p.returncode for p in procs])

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
__variables__(keep=0, names="p r s", back=0)

# ── cell 2 · run_mt8bk84pd08v77qbz4905kt1mx · succeeded ─────────────────────────────────────────────
import os, pickle, time, numpy as np
C = os.environ["CS_WORKDIR"] + "/.cache/"
R = []
for p in range(4):
    f = C + f"par_{p}.pkl"; st = os.stat(f)
    print(f"par_{p}.pkl {st.st_size} byte, mtime {time.strftime('%H:%M:%S', time.gmtime(st.st_mtime))} UTC")
    R.append(pickle.load(open(f, "rb")))
KM, NB = R[0]["KM"], R[0]["NB"]
print("pairs", sum(r["npairs"] for r in R), "fuse", sum(r["nfus"] for r in R), "times recorded", sum(r["nrec"] for r in R),
      "maxerr", max(r["maxerr"] for r in R))
H = np.array([[np.array(r["H"][k], dtype=np.float64).reshape(NB, NB, 4) for k in range(KM + 1)] for r in R])  # proc, level, a, b, 4
print("shape", H.shape)

def coarse(A, m):  # A: (..., NB, NB, 4) -> bins m x m
    f = NB // m
    s = A.shape[:-3]
    return A.reshape(*s, m, f, m, f, 4).sum(axis=(-4, -2))

def stats(A):
    """A: (m, m, 4) counts N, Sy, Sx, Sc. Returns E chi(c), U-statistic product, plug-in product, L1 of B and D"""
    N, Sy, Sx, Sc = A[..., 0], A[..., 1], A[..., 2], A[..., 3]
    Nt = N.sum()
    ok = N > 1
    U = ((Sy[ok] * Sx[ok] - Sc[ok]) / (N[ok] - 1)).sum() / Nt     # unbiased for sum_b N_b B_b D_b / N
    okk = N > 0
    P = (Sy[okk] * Sx[okk] / N[okk]).sum() / Nt
    LB = np.abs(Sy[okk]).sum() / Nt; LD = np.abs(Sx[okk]).sum() / Nt
    noise = np.sqrt(2 * N[okk] / np.pi).sum() / Nt                # E|S_b| under pure coin flips
    return Sc.sum() / Nt, U, P, LB, LD, noise, Nt

Hp = H.sum(axis=0)
SAVE = {}
print("\nlevel | N | E chi(c) (4 processes: mean ± err) | product given tau: 64x64 (U) | 16x16 (U) | 4x4 (U) | global B*D | L1(B) L1(D) noise(64)")
for k in range(1, KM + 1):
    e_p = [stats(coarse(H[p, k], 1))[0] for p in range(4)]
    u64_p = [stats(H[p, k])[1] for p in range(4)]
    u16_p = [stats(coarse(H[p, k], 16))[1] for p in range(4)]
    u4_p = [stats(coarse(H[p, k], 4))[1] for p in range(4)]
    g = coarse(Hp[k], 1)[0, 0]; Nt = g[0]
    e, u64, p64, LB, LD, noise, _ = stats(Hp[k])
    _, u16, _, LB16, LD16, n16, _ = stats(coarse(Hp[k], 16))
    _, u4, _, _, _, _, _ = stats(coarse(Hp[k], 4))
    glob = (g[1] / Nt) * (g[2] / Nt)
    se = lambda v: np.std(v, ddof=1) / 2
    print(f"{k} | {int(Nt)} | {e:+.5f} ± {se(e_p):.5f} | {u64:+.5f} ± {se(u64_p):.5f} | {u16:+.5f} ± {se(u16_p):.5f} | {u4:+.5f} ± {se(u4_p):.5f} | {glob:+.6f} | B {LB:.4f} D {LD:.4f} noise {noise:.4f} | 16x16: B {LB16:.4f} D {LD16:.4f} noise {n16:.4f}")
    SAVE[k] = dict(N=Nt, e=e, e_se=se(e_p), u64=u64, u64_se=se(u64_p), u16=u16, u16_se=se(u16_p), u4=u4, glob=glob, LB=LB, LD=LD, noise=noise, LB16=LB16, LD16=LD16, n16=n16,
                   EB=g[1] / Nt, ED=g[2] / Nt)
print("\nmarginals by level: E chi(n_y), E chi(n_x)")
for k in range(1, KM + 1):
    print(k, f"{SAVE[k]['EB']:+.5f} {SAVE[k]['ED']:+.5f}")
print("\nbias b(k) = -E chi(c)/2:", [round(-SAVE[k]['e'] / 2, 5) for k in range(1, KM + 1)])
pickle.dump(SAVE, open(C + "par_analisi.pkl", "wb"))

# ── cell 3 · run_70kjmadtad7f87mgvhq5h0rk4f · succeeded ─────────────────────────────────────────────
import numpy as np, os, pickle
# W = sum_{j>=0} 3^j u_j / pi^(S_j), S_j = a_0+...+a_j, a_j = 3+G_j, P(G=g)=2^-(g+1); u_j independent uniform units.
# E_u e(Re(zeta W)) = prod_j F(zeta 3^j / pi^S_j), F(th) = (cos 2pi Re th + cos 2pi Im th)/2.  zeta = 3^k a / pi.
rng = np.random.default_rng(20261230)
PI = 1 + 1j
J = 110; KMAX = 12; NCH = 40; CH = 25000
AS = [1, 2 + 1j, 1 + 2j, 3, 1 + 4j]           # a odd (not divisible by pi)
acc = np.zeros((len(AS), KMAX + 1)); acc2 = np.zeros_like(acc); accabs = np.zeros_like(acc)
jj = np.arange(J)
for ch in range(NCH):
    G = rng.geometric(0.5, size=(CH, J)) - 1
    S = np.cumsum(3 + G, axis=1)
    # theta0 = 3^j / pi^(S+1): modulus <= 1.06^j/4, computed with logarithms to stay within the floats
    logmod = jj * np.log(3.0) - (S + 1) * 0.5 * np.log(2.0)
    phase = -(S + 1) * (np.pi / 4)             # arg(1/pi^(S+1))
    th0 = np.exp(logmod) * np.exp(1j * phase)
    for ia, a in enumerate(AS):
        th = th0 * a
        re = th.real - np.round(th.real); im = th.imag - np.round(th.imag)
        for k in range(KMAX + 1):
            if k > 0:
                re = 3 * re; re -= np.round(re); im = 3 * im; im -= np.round(im)
            F = 0.5 * (np.cos(2 * np.pi * re) + np.cos(2 * np.pi * im))
            P = F.prod(axis=1)
            acc[ia, k] += P.sum(); acc2[ia, k] += (P * P).sum(); accabs[ia, k] += np.abs(F).prod(axis=1).sum()
n = NCH * CH
m = acc / n; se = np.sqrt(np.maximum(acc2 / n - m * m, 0) / n); ma = accabs / n
print("skeletons", n, "terms", J, "; rounding error on the repeated tripling <= 3^12 * 1e-16 = 5e-11")
print("max |theta0| seen in the last block:", float(np.abs(th0).max()))
for ia, a in enumerate(AS):
    print(f"a = {a}:")
    print("  k        :", " ".join(f"{k:9d}" for k in range(KMAX + 1)))
    print("  rho^(3^k a/pi):", " ".join(f"{v:+9.5f}" for v in m[ia]))
    print("  stat. err.:", " ".join(f"{v:9.5f}" for v in se[ia]))
    print("  E prod|F| :", " ".join(f"{v:9.5f}" for v in ma[ia]))
pickle.dump(dict(AS=AS, m=m, se=se, ma=ma, n=n), open(os.environ["CS_WORKDIR"] + "/.cache/par_rho_hat.pkl", "wb"))

