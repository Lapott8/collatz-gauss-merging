#!/usr/bin/env python3
# Claude Science — the python cells of one conversation, exported 2026-12-30 08:03 UTC
# assembled by Claude Science from its record of each cell (the cell's code as read back after it ran) — the code that RAN, nothing re-derived but for ACCOUNT-ID-REMOVED, which stands for an account's folder in a path, and for a cell marked kept, which stands indented inside try/except and ends with the statement that failed; run it top to bottom in one interpreter
# In this repository the comments and the printed text are translated from Italian into English; the statements are unchanged.

# ── cell 1 · run_x7ca36fafd0dzpgbyzzdbmvtrd · succeeded ─────────────────────────────────────────────
import numpy as np
def T(z):
    r,i=z
    if (r+i)%2==0: return ((r+i)//2,(i-r)//2)
    s=1 if (r+i)%4==1 else -1
    return (3*r+s,3*i) if r%2 else (3*r,3*i+s)
def orbit(z,n):
    o=[z]
    for _ in range(n): z=T(z); o.append(z)
    return o
cands=[]
for a in range(-40,41):
    for b in range(-40,41):
        x=orbit((a,b),80); y=orbit((a+1,b),80)
        fz=next((n for n in range(81) if x[n]==y[n]),None)
        if fz is None or not (22<=fz<=34): continue
        mx=max(max(abs(p[0]),abs(p[1])) for p in x[:fz+8]+y[:fz+8])
        # how long the two stay distinct but visibly apart
        cands.append((mx,fz,a,b))
cands.sort()
print(len(cands)); print(cands[:15])
mx,fz,a,b=cands[0]
x=orbit((a,b),fz+10); y=orbit((a+1,b),fz+10)
print("start",(a,b),"fusion step",fz)
for n in range(fz+6): print(n,x[n],y[n], "odd" if sum(x[n])%2 else "even", "odd" if sum(y[n])%2 else "even")

# ── cell 2 · run_5d1ge1zs05qftcbgj15k0sv39q · succeeded ─────────────────────────────────────────────
def draw(fig, axs, n, f):
    ax, bx = axs
    ax.clear(); bx.clear()
    set_frame(ax); set_frame(bx)
    m=min(n+1,NSTEP)
    px=X[n]+(X[m]-X[n])*f; py=Y[n]+(Y[m]-Y[n])*f
    ax.plot(np.r_[X[:n+1,0],px[0]], np.r_[X[:n+1,1],px[1]], lw=0.8, alpha=0.45, color="C0")
    ax.plot(np.r_[Y[:n+1,0],py[0]], np.r_[Y[:n+1,1],py[1]], lw=0.8, alpha=0.45, color="C1", ls="--")
    fused = n>=FUS
    ax.plot(*px, "o", ms=11, color="C0", label="first point, starts at −8 − 5i")
    ax.plot(*py, "s", ms=7, color="C1", mec="k", mew=0.6, label="second point, starts at −7 − 5i")
    ax.set_xlim(-27,19); ax.set_ylim(-19,15); ax.set_aspect("equal")
    ax.set_xlabel("real part"); ax.set_ylabel("imaginary part")
    ax.set_title(f"Step {n}" + (": merged, now they are the same point" if fused else ""))
    ax.grid(alpha=0.2, lw=0.5)
    bx.plot(np.arange(n+1), dist[:n+1], "-o", ms=3.5, color="0.25", lw=1.2)
    bx.set_xlim(-0.5,NSTEP+0.5); bx.set_ylim(-0.8, dist.max()*1.08)
    bx.set_xlabel("step"); bx.set_ylabel("distance between the two points")
    bx.set_title("How far apart they are")
    bx.axvline(FUS, color="0.6", lw=0.8, ls=":")
    if fused: bx.text(FUS+0.4, 3.0, "distance 0\nfrom step 22", fontsize=10, va="bottom")
    bx.grid(alpha=0.2, lw=0.5)

# Shows: collatz_gauss_due_punti.gif: Two nearby points that merge: on the left the complex plane with the two points moving step by step, on the right their distance at each step. The distance is back to 1 at steps 5, 10, 15 and 19, goes to 0 at step 22 and stays 0.
# Changed: title without a dash, note "distance 0 from step 22" next to the points instead of the arrow.
# Methods: collatz_gauss_due_punti.gif
# 1. We start from z = −8 − 5i and its neighbour z + 1 = −7 − 5i.
# 2. At each step the rule is applied: if the number is divisible by 1 + i it is divided by 1 + i, otherwise 3z + u is computed, with u one of the units 1, −1, i, −i chosen by the rule.
# 3. For both points 28 steps are computed, with their distance at each step.
# 4. Between one step and the next the point slides along a straight line only to help the eye: the true values are those at whole steps.
fig, axs = plt.subplots(1, 2, figsize=(9.2, 4.6), gridspec_kw=dict(width_ratios=[1.25,1]), layout="constrained")
def upd(k):
    n,f=frames[k]; draw(fig, axs, n, f)
    h,l=axs[0].get_legend_handles_labels()
    for lg in fig.legends: lg.remove()
    fig.legend(h,l,loc="outside lower center", ncols=2)
anim=FuncAnimation(fig, upd, frames=len(frames), interval=90)
anim.save("collatz_gauss_due_punti.gif", writer=PillowWriter(fps=11), dpi=80)
upd(len(frames)-1); fig.savefig(os.environ["CS_WORKDIR"]+"/.cache/anim_fine.png", dpi=80)
plt.close(fig)
import shutil
os.makedirs("/mnt/project-files/collatz", exist_ok=True)
dst="/mnt/project-files/collatz/collatz_gauss_due_punti.gif"
print("already exists:", os.path.exists(dst))
shutil.copy("collatz_gauss_due_punti.gif", dst); print(os.path.getsize(dst))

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
__variables__(keep=2, names="a b n x", back=0)

# ── cell 3 · run_2d4c9bd52p4wfjzzbdp8ymya1g · succeeded ─────────────────────────────────────────────
import os, sys, subprocess, textwrap, pickle, time, numpy as np
W = os.environ["CS_WORKDIR"] + "/.cache"
os.makedirs(W, exist_ok=True)
src = r'''
# Simulator of the pair in the form (base, other = 3^k * base + c), digits of the base drawn when needed.
# It records, at the active times, the level |k| and the class of c mod pi^5; at the common free times whether c is even or odd;
# the duration of the blocks (from one active time to the next) by starting level.
import sys, random, pickle
PIP=[(1,0)]
for j in range(12):
    r,i=PIP[-1]; PIP.append((r-i,r+i))
P3=[3**j for j in range(400)]
def divpi(r,i):
    assert (r+i)%2==0
    return (r+i)//2,(i-r)//2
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
def cls5(r,i):
    x=0
    for j in range(5):
        d=(r+i)&1
        if d: r-=1
        x|=d<<j
        r,i=(r+i)//2,(i-r)//2
    return x
def run(seed,npairs,TMAX,d=(1,0),KM=40):
    rnd=random.Random(seed); gb=rnd.getrandbits
    act=[[0]*32 for _ in range(KM+1)]      # active times: level, class of c mod pi^5
    cf=[[0,0] for _ in range(KM+1)]        # common free times: c even, c odd
    bl=[[0,0,0] for _ in range(KM+1)]      # blocks: number, sum of durations, sum of squares
    wv=[[0]*8 for _ in range(KM+1)]        # common free times: valuation of c (0..6, 7 = at least 7)
    fus=[]; nfus=0
    for _ in range(npairs):
        br=bi=0; m=0; pb=po=0; k=0; cr,ci=d; last=None; lastk=0
        for t in range(TMAX):
            if k==0 and cr==0 and ci==0:
                fus.append(t); nfus+=1; break
            while m<3:
                if gb(1): br+=PIP[m][0]; bi+=PIP[m][1]
                m+=1
            p3=P3[k]; orr=p3*br+cr; oi=p3*bi+ci
            kk=k if k<KM else KM
            if pb==0 and po==0:
                if (cr+ci)&1:
                    cf[kk][1]+=1; act[kk][cls5(cr,ci)]+=1; wv[kk][0]+=1
                    if last is not None:
                        L=t-last; e=bl[lastk]; e[0]+=1; e[1]+=L; e[2]+=L*L
                    last=t; lastk=kk
                else:
                    cf[kk][0]+=1
                    r_,i_=cr,ci; w=0
                    while w<7 and (r_+i_)%2==0: r_,i_=(r_+i_)//2,(i_-r_)//2; w+=1
                    wv[kk][w]+=1
            # step of the base
            if pb>0:
                nb=divpi(br,bi); pb-=1; bo=False
            elif (br+bi)&1:
                ub=unit(br,bi); nb=divpi(3*br+ub[0],3*bi+ub[1]); pb=2; bo=True
            else:
                nb=divpi(br,bi); bo=False
            # step of the other point
            if po>0:
                po-=1; oo=False
            elif (orr+oi)&1:
                uo=unit(orr,oi); po=2; oo=True
            else:
                oo=False
            m-=1
            if not bo and not oo:
                cr,ci=divpi(cr,ci); br,bi=canon(nb[0],nb[1],m)
            elif not bo and oo:
                cr,ci=divpi(3*cr+uo[0],3*ci+uo[1]); k+=1; br,bi=canon(nb[0],nb[1],m)
            elif bo and not oo:
                if k>=1:
                    q=P3[k-1]; cr,ci=divpi(cr-q*ub[0],ci-q*ub[1]); k-=1; br,bi=canon(nb[0],nb[1],m)
                else:
                    cr,ci=divpi(ub[0]-3*cr,ub[1]-3*ci); k=1
                    nb=divpi(orr,oi); br,bi=canon(nb[0],nb[1],m); pb,po=po,pb
            else:
                cr,ci=divpi(3*cr+uo[0]-p3*ub[0],3*ci+uo[1]-p3*ub[1]); br,bi=canon(nb[0],nb[1],m)
    return dict(act=act,cf=cf,bl=bl,wv=wv,fus=fus,npairs=npairs,TMAX=TMAX,d=d)
if __name__=="__main__":
    seed=int(sys.argv[1]); npairs=int(sys.argv[2]); TMAX=int(sys.argv[3]); out=sys.argv[4]
    res=run(seed,npairs,TMAX)
    pickle.dump(res,open(out,"wb"))
'''
open(W + "/fattore8_sim.py", "w").write(src)
# short test: comparison with the known exact values of f_k(1)
t0=time.time()
subprocess.run([sys.executable, "-I", W+"/fattore8_sim.py", "1", "40000", "64", W+"/f8_test.pkl"], check=True)
r=pickle.load(open(W+"/f8_test.pkl","rb")); fus=np.array(r["fus"])
print("seconds", round(time.time()-t0,1), "cpu", os.cpu_count())
for kk,ex in ((12,744/4096),(16,15924/65536),(20,0.29213),(24,0.33270)):
    p=(fus+2<=kk).sum()/r["npairs"]; print(kk, "simulated", round(p,4), "exact", round(ex,4), "std error", round((ex*(1-ex)/r["npairs"])**.5,4))
bl=np.array(r["bl"]); print("blocks level 0..3: mean", np.round(bl[:4,1]/np.maximum(bl[:4,0],1),3), "n", bl[:4,0])

# ── A separate Python from here: the variables above aren't in it ──
__variables__(keep=0, names="W p t0", back=0)

# ── cell 4 · run_4eqy47anrpmfmjcpvpmws8mf28 · succeeded ─────────────────────────────────────────────
import os, sys, subprocess, time
W = os.environ["CS_WORKDIR"] + "/.cache"
t0=time.time()
ps=[subprocess.Popen([sys.executable, "-I", W+"/fattore8_sim.py", str(100+s), "200000", "8192", W+f"/f8_run_{s}.pkl"]) for s in range(3)]
rc=[p.wait() for p in ps]
print("exit codes", rc, "seconds", round(time.time()-t0))

# ── Back in the earlier Python, with its variables as cell 2 left them. This file is missing a cell that ran in this Python session. If you re-run the file, the cells below may give different results ──
__variables__(keep=0, names="T a anim axs b cands draw dst fig fz mx n np orbit shutil upd x y", back=2)

# ── cell 5 · run_1evkvjpm4768vvzhr2re53567p · succeeded ─────────────────────────────────────────────
import pickle, numpy as np, os
W = os.environ["CS_WORKDIR"] + "/.cache"
R=[pickle.load(open(W+f"/f8_run_{s}.pkl","rb")) for s in range(3)]
act=sum(np.array(r["act"]) for r in R); cf=sum(np.array(r["cf"]) for r in R); bl=sum(np.array(r["bl"],dtype=float) for r in R); wv=sum(np.array(r["wv"]) for r in R)
fus=np.concatenate([r["fus"] for r in R]); npairs=sum(r["npairs"] for r in R)
print("pairs", npairs, "merged within 8192 steps", len(fus), "active times", act.sum(), "common free times", cf.sum())
for t in (256,1024,4096): print("P(tau>t)*sqrt(t), t =",t, round((npairs-(fus<=t).sum())/npairs*t**.5,3))
def tv(cnt, J):
    # odd classes mod pi^J: groups the 16 indices (digits 1..4) by the first J-1 digits after digit 0
    odd=cnt[1::2].astype(float)            # index = digits; odd -> bit0 = 1
    idx=np.arange(16); g=np.array([odd[(idx & ((1<<(J-1))-1))==j].sum() for j in range(1<<(J-1))])
    n=g.sum(); m=len(g); p=g/n
    return 0.5*np.abs(p-1/m).sum(), 0.5*m*np.sqrt(2*(1/m)*(1-1/m)/(np.pi*n))
print("\nlev   n_active   P(c odd | common free)  +-      mean block +-     TV mod pi^3 (noise)  TV mod pi^4 (noise)  TV mod pi^5 (noise)")
rows=[]
for k in range(0,31):
    n=act[k].sum()
    if n<2000: continue
    po=cf[k,1]/cf[k].sum(); se=(po*(1-po)/cf[k].sum())**.5
    mu=bl[k,1]/bl[k,0]; sd=((bl[k,2]/bl[k,0]-mu**2)/bl[k,0])**.5
    t3,t4,t5=tv(act[k],3),tv(act[k],4),tv(act[k],5)
    rows.append((k,n,po,se,mu,sd,t3,t4,t5))
    print(f"{k:3d} {n:10d}   {po:.4f} {se:.4f}   {mu:.4f} {sd:.4f}   {t3[0]:.4f} ({t3[1]:.4f})   {t4[0]:.4f} ({t4[1]:.4f})   {t5[0]:.4f} ({t5[1]:.4f})")
print("\nlaw of w = valuation of c at the common free times (expected uniform: 1/2, 1/4, 1/8, ...):")
for k in (0,1,2,3,4,5,6,8,10,12,16,20):
    if wv[k].sum()>0: print(k, np.round(wv[k]/wv[k].sum(),4))
far=slice(8,31); n=cf[far].sum(); po=cf[far,1].sum()/n
print("\nlevels 8..30 together: P(c odd | common free) =", round(po,5), "+-", round((po*(1-po)/n)**.5,5), " mean block =", round(bl[far,1].sum()/bl[far,0].sum(),4), " n blocks", int(bl[far,0].sum()))
pickle.dump(dict(act=act,cf=cf,bl=bl,wv=wv,npairs=npairs,nfus=len(fus)),open(W+"/f8_somma.pkl","wb"))

# ── cell 6 · run_qmqdd4ef6jht3dchmde436n73s · succeeded ─────────────────────────────────────────────
import itertools
def divpi(r,i):
    assert (r+i)%2==0
    return (r+i)//2,(i-r)//2
def unit(r,i):
    s=1 if (r+i)%4==1 else -1
    return (s,0) if r%2 else (0,s)
def val(r,i,cap=40):
    w=0
    while w<cap and (r+i)%2==0 and (r,i)!=(0,0): r,i=divpi(r,i); w+=1
    return w
UN=[(1,0),(-1,0),(0,1),(0,-1)]
bad=0; tot=0; tab={}
for k in range(0,9):
    p3=3**k
    for cr in range(-40,41):
        for ci in range(-40,41):
            if (cr+ci)%2 or (cr,ci)==(0,0): continue
            w=val(cr,ci)
            par=[]
            for ub in UN:          # the base is odd and congruent to ub mod pi^3: b = ub is enough (+ multiples of pi^3, checked below)
                for tr,ti in ((0,0),(3,-5),(-7,2)):
                    # b = ub + pi^3 * t ; pi^3 = -2+2i
                    br=ub[0]+(-2*tr-2*ti); bi=ub[1]+(2*tr-2*ti)
                    assert unit(br,bi)==ub
                    orr=p3*br+cr; oi=p3*bi+ci
                    uo=unit(orr,oi)
                    n=(3*cr+uo[0]-p3*ub[0], 3*ci+uo[1]-p3*ub[1])
                    c1=divpi(*n); c2=divpi(*c1); c3=divpi(*c2)
                    par.append((ub,(c3[0]+c3[1])%2))
            byu={}
            for ub,p in par: byu.setdefault(ub,set()).add(p)
            assert all(len(s)==1 for s in byu.values())     # does not depend on the rest of b
            odd=sum(next(iter(s)) for s in byu.values())     # how many of the 4 units give an odd c''
            tot+=1
            key=(min(w,4),odd); tab[key]=tab.get(key,0)+1
            if w in (1,2): bad+= (odd!=2)
            elif w==3: bad+= (odd!=4)
            else: bad+= (odd!=0)
print("cases", tot, "exceptions", bad)
print("w (4 = at least 4), number of units out of 4 that give an odd c'': cases"); 
for key in sorted(tab): print(key, tab[key])

