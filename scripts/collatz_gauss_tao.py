#!/usr/bin/env python3
# Claude Science — the python cells of one conversation, exported 2026-12-30 09:35 UTC
# assembled by Claude Science from its record of each cell (the cell's code as read back after it ran) — the code that RAN, nothing re-derived but for ACCOUNT-ID-REMOVED, which stands for an account's folder in a path, and for a cell marked kept, which stands indented inside try/except and ends with the statement that failed; run it top to bottom in one interpreter
# In this repository the comments and the printed text are translated from Italian into English; the statements are unchanged.

# ── cell 1 · run_ft3bc4sbvx9whrvp1edc0phq5j · succeeded ─────────────────────────────────────────────
import random, math, cmath, time, os, pickle
import numpy as np
t0=time.time()
PI=complex(1,1)
# ---------- characters: theta = g / pi^J, e_theta(w) = exp(2 pi i Re(theta w)) ----------
THETA=[("J=1 g=1",1/PI),("J=2 g=1",1/PI**2),("J=2 g=i",1j/PI**2),("J=3 g=1",1/PI**3),("J=3 g=i",1j/PI**3),
       ("J=4 g=1",1/PI**4),("J=4 g=i",1j/PI**4),("J=4 g=1+2i",(1+2j)/PI**4),("J=4 g=2+i",(2+1j)/PI**4)]
# ---------- (A) a single history, i.i.d. skeleton: exact Riesz product given the skeleton ----------
def pot_inv_pi(age):
    """(1/pi)^age = ((1-i)/2)^age, exact in floating point"""
    tab=np.array([(1-1j)**r for r in range(8)])
    return tab[age%8]*np.power(16.0,age//8)/np.power(2.0,age)
def riesz(k, theta, n=400000, A=70, seed=1):
    rng=np.random.default_rng(seed)
    G=rng.geometric(0.5,size=(n,A))-1            # P(j)=2^-(j+1), j>=0
    age=np.cumsum(3+G,axis=1)                    # divisions elapsed since the a-th odd step, counting backwards
    a=np.arange(A)
    v=theta*np.power(3.0,k+a)[None,:]*pot_inv_pi(age)
    f=0.5*(np.cos(2*np.pi*v.real)+np.cos(2*np.pi*v.imag))
    p=np.prod(f,axis=1)
    return p.mean(), p.std()/math.sqrt(n), np.mean(np.abs(p))
RZ={}
for k in range(0,11):
    for nm,th in THETA:
        RZ[(k,nm)]=riesz(k,th,seed=100+k)
print("Riesz done", round(time.time()-t0),"s")

# ---------- (B) true pairs z, z+1 with exact integers ----------
def unita(r,i):
    s=1 if (r+i)%4==1 else -1
    return (s,0) if r%2 else (0,s)
random.seed(20261230); NP=2600; S=1500; BITS=640
recK=[]; recC=[]; recWl=[]; recWd=[]; maxdev=0.0; nrec=0
P3=[3**j for j in range(64)]
for pp in range(NP):
    xr=random.getrandbits(BITS)-(1<<(BITS-1)); xi=random.getrandbits(BITS)-(1<<(BITS-1))
    yr=xr+1; yi=xi
    px=py=0; mx=my=0; Wx=0j; Wy=0j
    for t in range(S):
        if px==0 and py==0:
            if xr==yr and xi==yi and mx==my: break            # merged
            k=my-mx
            if t>=160 and t%3==0 and abs(k)<=10:
                if k>=0: cr=yr-P3[k]*xr; ci=yi-P3[k]*xi; Wl=Wx; Wd=Wy
                else:    cr=xr-P3[-k]*yr; ci=xi-P3[-k]*yi; Wl=Wy; Wd=Wx
                kk=abs(k)
                if kk<=7:
                    dev=abs(complex(cr,ci)-(Wd-P3[kk]*Wl)); 
                    if dev>maxdev: maxdev=dev
                recK.append(kk); recC.append((cr%16,ci%16)); recWl.append(Wl); recWd.append(Wd); nrec+=1
        # step V of x
        if px>0: px-=1
        elif (xr+xi)&1:
            u=unita(xr,xi); xr=3*xr+u[0]; xi=3*xi+u[1]; px=2; mx+=1; Wx=3*Wx+complex(*u)
        xr,xi=(xr+xi)>>1,(xi-xr)>>1; Wx=Wx/PI
        if py>0: py-=1
        elif (yr+yi)&1:
            u=unita(yr,yi); yr=3*yr+u[0]; yi=3*yi+u[1]; py=2; my+=1; Wy=3*Wy+complex(*u)
        yr,yi=(yr+yi)>>1,(yi-yr)>>1; Wy=Wy/PI
    if pp%650==0: print("pair",pp,"record",nrec,round(time.time()-t0),"s",flush=True)
recK=np.array(recK); recC=np.array(recC); recWl=np.array(recWl); recWd=np.array(recWd)
print("record", nrec, "largest discrepancy |c - (W' - 3^k W)| at levels <= 7:", maxdev, "time", round(time.time()-t0),"s")
cache=os.environ["CS_WORKDIR"]+"/.cache"; pickle.dump(dict(K=recK,C=recC,Wl=recWl,Wd=recWd,RZ=RZ),open(cache+"/tao_test.pkl","wb"))
c=recC[:,0]+1j*recC[:,1]
print("\nlevel | n | character | |E e(c)| true | |E e(-3^k W)| in the pair | |E e(W')| | product of the two | Riesz, a single history (± error) | noise 1/sqrt(n)")
for k in range(1,9):
    sel=recK==k; n=int(sel.sum())
    if n<2000: continue
    for nm,th in THETA:
        ec=np.exp(2j*np.pi*(th*c[sel]).real).mean()
        ew=np.exp(-2j*np.pi*(th*(3.0**k)*recWl[sel]).real).mean()
        ed=np.exp(2j*np.pi*(th*recWd[sel]).real).mean()
        r=RZ[(k,nm)]
        print(f"{k} | {n} | {nm:11s} | {abs(ec):.4f} | {abs(ew):.4f} | {abs(ed):.4f} | {abs(ew*ed):.4f} | {r[0]:+.4f} (±{r[1]:.4f}) | {1/math.sqrt(n):.4f}")

# ── cell 2 · run_8zc2mv5zfghmvbhkypvq3mjvwh · succeeded ─────────────────────────────────────────────
import pickle, os, numpy as np
d=pickle.load(open(os.environ["CS_WORKDIR"]+"/.cache/f8_somma.pkl","rb"))
wv=np.array(d["wv"],float); act=np.array(d["act"],float)
geo=np.array([2.0**-(j+1) for j in range(7)]+[2.0**-7])
print("level | n common free times | P(w=j) - 2^-(j+1), j=0..6 and >=7 | noise 1/sqrt(n)")
for k in range(0,15):
    n=wv[k].sum(); p=wv[k]/n
    print(k, int(n), " ".join(f"{x:+.5f}" for x in (p-geo)), f"| {1/np.sqrt(n):.5f}")
print("\ndeviation multiplied by 3^k")
for k in range(0,12):
    n=wv[k].sum(); p=wv[k]/n
    print(k, " ".join(f"{x*3.0**k:+8.2f}" for x in (p-geo)), f"| noise*3^k {3.0**k/np.sqrt(n):.2f}", f"| v2(k)={(k&-k).bit_length()-1 if k else '-'}")
# active times: c odd, class mod pi^5 (bit j = digit j); uniformity on the 16 odd classes
print("\nactive times: TV distance from the 16 odd classes being uniform, and x 3^k")
for k in range(0,12):
    a=act[k]; n=a.sum(); odd=a[1::2]/n
    tv=0.5*np.abs(odd-1/16).sum()
    print(k,int(n),f"TV={tv:.5f}  x3^k={tv*3.0**k:.2f}  noise~{0.5*16*np.sqrt(1/16/n)*0.8:.5f}", " classes:", " ".join(f"{x*16:.3f}" for x in odd))

# ── cell 3 · run_vkk1bajrvc1wzcm3hhygx44gmx · succeeded ─────────────────────────────────────────────
import pickle, os, numpy as np
d=pickle.load(open(os.environ["CS_WORKDIR"]+"/.cache/f8_somma.pkl","rb"))
bl=np.array(d["bl"],float); cf=np.array(d["cf"],float)
print("level | blocks | mean duration | standard error | (8 - duration) x 3^k | P(c odd | common free) - 1/2, and x 3^k")
for k in range(0,13):
    n,s,s2=bl[k]; m=s/n; se=np.sqrt((s2/n-m*m)/n)
    p=cf[k][1]/cf[k].sum()-0.5; sp=0.5/np.sqrt(cf[k].sum())
    print(f"{k:2d} | {int(n):8d} | {m:.4f} | {se:.4f} | {(8-m)*3.0**k:8.2f} (± {se*3.0**k:.2f}) | {p:+.5f} (± {sp:.5f})  x3^k = {p*3.0**k:+.2f}")
tot=bl[8:31].sum(axis=0); print("levels 8-30: mean duration", tot[1]/tot[0])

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
__variables__(keep=0, names="P3 a c ci cr d k m r s t t0", back=0)

# ── cell 4 · run_nftgjnh4ycfy31w4cp4ms8t4y2 · succeeded ─────────────────────────────────────────────
import os, sys, time, pickle, subprocess, textwrap
W=os.environ["CS_WORKDIR"]; C=W+"/.cache"
src = r'''
# Pair (base, other = 3^k*base + c) with lazy digits. At the common free times it records:
# level (0..KM), age = number of common free times since the last visit to level 0 (in log2 classes),
# mono = no descent of the level since the last level 0, class of c mod pi^6 (64 classes, bit j = digit j).
import sys, random, pickle
PIP=[(1,0)]
for j in range(12):
    r,i=PIP[-1]; PIP.append((r-i,r+i))
P3=[3**j for j in range(2000)]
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
def cls6(r,i):
    x=0
    for j in range(6):
        d=(r+i)&1
        if d: r-=1
        x|=d<<j
        r,i=(r+i)//2,(i-r)//2
    return x
def run(seed,npairs,TMAX,d=(1,0),KM=12,NA=12):
    rnd=random.Random(seed); gb=rnd.getrandbits
    H=[[[[0]*64 for _ in range(2)] for _ in range(NA+1)] for _ in range(KM+1)]
    nfus=0
    for _ in range(npairs):
        br=bi=0; m=0; pb=po=0; k=0; cr,ci=d; age=0; mono=1
        for t in range(TMAX):
            if k==0:
                if cr==0 and ci==0:
                    nfus+=1; break
                age=0; mono=1
            while m<3:
                if gb(1): br+=PIP[m][0]; bi+=PIP[m][1]
                m+=1
            p3=P3[k]; orr=p3*br+cr; oi=p3*bi+ci
            if pb==0 and po==0:
                if k<=KM:
                    a=age.bit_length()
                    if a>NA: a=NA
                    H[k][a][mono][cls6(cr,ci)]+=1
                age+=1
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
            if not bo and not oo:
                cr,ci=divpi(cr,ci); br,bi=canon(nb[0],nb[1],m)
            elif not bo and oo:
                cr,ci=divpi(3*cr+uo[0],3*ci+uo[1]); k+=1; br,bi=canon(nb[0],nb[1],m)
            elif bo and not oo:
                if k>=1:
                    q=P3[k-1]; cr,ci=divpi(cr-q*ub[0],ci-q*ub[1]); k-=1; mono=0; br,bi=canon(nb[0],nb[1],m)
                else:
                    cr,ci=divpi(ub[0]-3*cr,ub[1]-3*ci); k=1
                    nb=divpi(orr,oi); br,bi=canon(nb[0],nb[1],m); pb,po=po,pb
            else:
                cr,ci=divpi(3*cr+uo[0]-p3*ub[0],3*ci+uo[1]-p3*ub[1]); br,bi=canon(nb[0],nb[1],m)
    return dict(H=H,npairs=npairs,TMAX=TMAX,d=d,nfus=nfus)
if __name__=="__main__":
    seed=int(sys.argv[1]); npairs=int(sys.argv[2]); TMAX=int(sys.argv[3]); out=sys.argv[4]
    pickle.dump(run(seed,npairs,TMAX),open(out,"wb"))
'''
open(C+"/tao_eta_sim.py","w").write(src)
print("cpu:", os.cpu_count(), "affinity:", len(os.sched_getaffinity(0)))
t0=time.time()
r=subprocess.run([sys.executable, C+"/tao_eta_sim.py","1","2000","1024",C+"/tao_eta_test.pkl"],capture_output=True,text=True)
print("rc",r.returncode, r.stderr[-500:], "time", round(time.time()-t0,1),"s for 2000 pairs x 1024 steps")
import numpy as np
d=pickle.load(open(C+"/tao_eta_test.pkl","rb")); H=np.array(d["H"])
print(H.shape, "common free times:", H.sum(), "merged:", d["nfus"])
print("by level:", H.sum(axis=(1,2,3)))

# ── A separate Python from here: the variables above aren't in it ──
__variables__(keep=0, names="C H W d p s t0", back=0)

# ── cell 5 · run_gvh5mxkea401ychq5csfg5sf41 · succeeded ─────────────────────────────────────────────
import os, sys, time, pickle, subprocess
import numpy as np
W=os.environ["CS_WORKDIR"]; C=W+"/.cache"
t0=time.time()
procs=[subprocess.Popen([sys.executable, C+"/tao_eta_sim.py",str(1000+s),"2000000","1024",C+f"/tao_eta_{s}.pkl"]) for s in range(4)]
rc=[p.wait() for p in procs]
print("rc",rc,"time",round(time.time()-t0),"s")
H=None; nf=0; npairs=0
for s in range(4):
    d=pickle.load(open(C+f"/tao_eta_{s}.pkl","rb")); h=np.array(d["H"],dtype=np.int64)
    H=h if H is None else H+h; nf+=d["nfus"]; npairs+=d["npairs"]
pickle.dump(dict(H=H,npairs=npairs,nfus=nf,TMAX=1024,d=(1,0)),open(C+"/tao_eta_somma.pkl","wb"))
print("pairs",npairs,"fuse",nf,"common free times",H.sum())
print("by level:",H.sum(axis=(1,2,3)))

# ── A separate Python from here: the variables above aren't in it ──
__variables__(keep=0, names="C H a c d h k n p r tot tv unita", back=0)

# ── cell 6 · run_yv2rmggfjt2r8pfta6cy1kjkzk · succeeded ─────────────────────────────────────────────
import os, pickle, numpy as np
C=os.environ["CS_WORKDIR"]+"/.cache"
ana = r'''
import numpy as np
def gruppi5():
    # odd classes mod pi^5 (index = d1+2d2+4d3+8d4): U = units, L = 3*units, M = the other 8
    U=[0,13,14,15]; L=[5,6,7,8]; M=[1,2,3,4,9,10,11,12]
    return U,L,M
def tabella(H, livelli=range(1,9), stampa=print):
    H=np.asarray(H,dtype=float)            # [level][age][mono][class mod pi^6]
    odd6=H[...,1::2]                       # c odd: 32 classes mod pi^6
    odd5=odd6[...,:16]+odd6[...,16:]       # reduced mod pi^5: 16 classes (bit 5 summed)
    U,L,M=gruppi5()
    out={}
    for k in livelli:
        tot=H[k].sum(); 
        stampa(f"\nLEVEL {k}: common free times {int(tot)}")
        stampa(" age (common free times since level 0) | proportion | P(c odd)-1/2 ± err | TV on 16 classes mod pi^5 (active) | TV expected from noise alone | n active | units/3*units/others (1 = uniform)")
        for a in range(1,12):
            h=H[k][a].sum(axis=0); n=h.sum()
            if n<2000: continue
            o=odd5[k][a].sum(axis=0); no=o.sum()
            p=no/n-0.5; ep=0.5/np.sqrt(n)
            q=o/no; tv=0.5*np.abs(q-1/16).sum(); rum=np.sqrt(15/(2*np.pi*no))
            g=[q[U].mean()*16,q[L].mean()*16,q[M].mean()*16]
            lo=1<<(a-1); hi=(1<<a)-1
            stampa(f"  {lo:4d}-{hi:<4d} | {n/tot:6.3f} | {p:+.4f} ± {ep:.4f} | {tv:.4f} | {rum:.4f} | {int(no):9d} | {g[0]:.3f} {g[1]:.3f} {g[2]:.3f}")
            out[(k,a)]=(n,p,tv,rum,no,g)
        for mono in (1,0):
            h=H[k][:,mono].sum(axis=0); n=h.sum()
            if n<2000: continue
            o=odd5[k][:,mono].sum(axis=0); no=o.sum(); q=o/no; tv=0.5*np.abs(q-1/16).sum()
            stampa(f"  {'direct climb (no descent)' if mono else 'with at least one descent'}: proportion {n/tot:.3f}, P(odd)-1/2 = {no/n-0.5:+.4f} ± {0.5/np.sqrt(n):.4f}, TV = {tv:.4f} (noise {np.sqrt(15/(2*np.pi*no)):.4f})")
            out[(k,'mono',mono)]=(n,no/n-0.5,tv)
        o=odd5[k].sum(axis=(0,1)); no=o.sum(); q=o/no; tv=0.5*np.abs(q-1/16).sum()
        stampa(f"  ALL: TV = {tv:.4f} (noise {np.sqrt(15/(2*np.pi*no)):.4f}), TV x 3^k = {tv*3.0**k:.2f}")
        out[(k,'tutti')]=(no,tv)
    return out
'''
open(C+"/tao_eta_ana.py","w").write(ana)
ns={}; exec(ana,ns)
d=pickle.load(open(C+"/tao_eta_test.pkl","rb"))
r=ns["tabella"](d["H"],livelli=range(1,4))

# ── A separate Python from here: the variables above aren't in it ──
__variables__(keep=0, names="C H d k npairs ns r", back=0)

# ── cell 7 · run_hmt25y8tfj12kgpaa59z7bdrw9 · succeeded ─────────────────────────────────────────────
import os, pickle, numpy as np
C=os.environ["CS_WORKDIR"]+"/.cache"
ns={}; exec(open(C+"/tao_eta_ana.py").read(),ns)
d=pickle.load(open(C+"/tao_eta_somma.pkl","rb"))
print("pairs",d["npairs"],"fuse",d["nfus"])
r=ns["tabella"](d["H"],livelli=range(1,9))
print("\nSUMMARY: TV x 3^k by level:", {k: round(r[(k,'tutti')][1]*3.0**k,2) for k in range(1,9)})
print("noise x 3^k:", {k: round(np.sqrt(15/(2*np.pi*r[(k,'tutti')][0]))*3.0**k,2) for k in range(1,9)})

# ── A separate Python from here: the variables above aren't in it ──
__variables__(keep=0, names="C H a c ci cr k n nm ns p r s src t tot u unita", back=0)

# ── cell 8 · run_dce30yh0kg6b1qa64d4hdrjbf2 · succeeded ─────────────────────────────────────────────
import os, sys, random, collections, math
C=os.environ["CS_WORKDIR"]+"/.cache"
sys.path.insert(0,C)
src=open(C+"/tao_eta_sim.py").read()
# same dynamics, but it records the exact values of c at the active times (c odd) for level <= 4
src2=src.replace("H[k][a][mono][cls6(cr,ci)]+=1","H[k][a][mono][cls6(cr,ci)]+=1\n                    if k<=4 and ((cr+ci)&1): CNT[k][(cr,ci)]+=1")
ns={"CNT":[collections.Counter() for _ in range(5)]}
exec(src2.split('if __name__')[0],ns)
res=ns["run"](77,100000,512)
CNT=ns["CNT"]
def cls5name(c):
    r,i=c
    # group mod pi^5: units, 3*units, others
    for nm,base in (("unit",(1,0)),("3*unit",(3,0))):
        for u in ((1,0),(-1,0),(0,1),(0,-1)):
            br=base[0]*u[0]; bi=base[0]*u[1]
            dr,di=r-br,i-bi
            # divisible by pi^5 = -4-4i  <=>  (dr+di*i)/(−4−4i) integer: (dr+di i)(−4+4i)/32
            a=-4*dr-4*di; b=4*dr-4*di
            if a%32==0 and b%32==0: return nm
    return "others"
for k in range(1,5):
    tot=sum(CNT[k].values()); vals=CNT[k]
    n2=[r*r+i*i for (r,i),w in vals.items() for _ in (0,)]
    wsum=collections.Counter()
    for c,w in vals.items(): wsum[cls5name(c)]+=w
    med=sorted((r*r+i*i,w) for (r,i),w in vals.items()); acc=0; q={}
    for nrm,w in med:
        acc+=w
        for p in (0.1,0.5,0.9):
            if p not in q and acc>=p*tot: q[p]=math.sqrt(nrm)
    print(f"\nLEVEL {k}: active times {tot}, distinct values of c {len(vals)}, |c| at 10/50/90%: {q[0.1]:.1f} {q[0.5]:.1f} {q[0.9]:.1f}  (3^k = {3**k})")
    print("  proportions of the groups mod pi^5 (uniform: 0.25 / 0.25 / 0.50):", {g:round(w/tot,4) for g,w in wsum.items()})
    print("  the 14 most frequent values: (c, proportion, group, c divisible by 3?)")
    for c,w in vals.most_common(14):
        print(f"    {str(c):>12} {w/tot:.4f} {cls5name(c):9s} {'yes' if c[0]%3==0 and c[1]%3==0 else 'no'}")
    div3=sum(w for (r,i),w in vals.items() if r%3==0 and i%3==0)
    print("  proportion of c divisible by 3:", div3/tot)
    # proportions of the groups among the 'small' c (|c| <= 3^k) and among the 'large' ones
    for nome,cond in (("|c| <= 3^k",lambda n:n<=9**k),("|c| > 3^k",lambda n:n>9**k)):
        ws=collections.Counter(); t=0
        for (r,i),w in vals.items():
            if cond(r*r+i*i): ws[cls5name((r,i))]+=w; t+=w
        print(f"  {nome}: proportion {t/tot:.3f}; groups:", {g:round(w/t,4) for g,w in ws.items()})

# ── A separate Python from here: the variables above aren't in it ──
__variables__(keep=0, names="C H a c ci cr d k m n ns r res s src src2 tot w", back=0)

# ── cell 9 · run_nrf2mq6p90wsfd5d2f0d6qwahx · succeeded ─────────────────────────────────────────────
import os, collections, math
C=os.environ["CS_WORKDIR"]+"/.cache"
src=open(C+"/tao_eta_sim.py").read().split('if __name__')[0]
# records, at each common free time, the transition previous (level, c) -> current (level, c) when the current c is small
src2=src.replace("H[k][a][mono][cls6(cr,ci)]+=1",
 "H[k][a][mono][cls6(cr,ci)]+=1\n                if 2<=k<=5:\n                    TOT[k]+=1\n                    if cr*cr+ci*ci<=5: TR[k][(prev,(cr,ci))]+=1\n                prev=(k,cr,ci)")
src2=src2.replace("br=bi=0; m=0; pb=po=0; k=0; cr,ci=d; age=0; mono=1","br=bi=0; m=0; pb=po=0; k=0; cr,ci=d; age=0; mono=1; prev=None")
ns={"TR":[collections.Counter() for _ in range(6)],"TOT":[0]*6}
exec(src2,ns)
res=ns["run"](78,60000,512)
for k in range(2,6):
    tr=ns["TR"][k]; tot=ns["TOT"][k]; s=sum(tr.values())
    print(f"\nLEVEL {k}: common free times {tot}; with |c|^2 <= 5: {s} ({s/tot:.4f}; x3^k = {s/tot*3**k:.2f})")
    # aggregates by (previous level, |c_prev|^2, ratio |c_prev|/3^k_prev)
    agg=collections.Counter()
    for (prev,cur),w in tr.items():
        kp,r,i=prev; n=r*r+i*i
        agg[(kp, n if n<=40 else ('large', round(math.sqrt(n)/3**kp,2)))]+=w
    for key,w in agg.most_common(12):
        print("   from level",key[0],"with |c|^2 =",key[1],":",round(w/s,4))
    print("   most frequent examples (previous -> current):")
    for (prev,cur),w in tr.most_common(6):
        print("     ",prev,"->",cur,round(w/s,4))

# ── A separate Python from here: the variables above aren't in it ──
__variables__(keep=0, names="C H a c ci cr d h k npairs r s s2 src w", back=0)

# ── cell 10 · run_5yec7kp49ahjzwcnakjs047xfk · succeeded ────────────────────────────────────────────
import os, sys, pickle, subprocess, numpy as np
C=os.environ["CS_WORKDIR"]+"/.cache"
src=open(C+"/tao_eta_sim.py").read()
# H[level][s][0][class mod pi^6], s = number of bits of |c|^2 (0..47): |c| about 2^(s/2)
s2=src.replace("def run(seed,npairs,TMAX,d=(1,0),KM=12,NA=12):","def run(seed,npairs,TMAX,d=(1,0),KM=12,NA=47):")
s2=s2.replace("a=age.bit_length()","a=(cr*cr+ci*ci).bit_length()")
s2=s2.replace("H[k][a][mono][cls6(cr,ci)]+=1","H[k][a][0][cls6(cr,ci)]+=1")
s2=s2.replace("age = number of common free times since the last visit to level 0 (in log2 classes)","s = number of bits of |c|^2 (size of the gap), in place of the age")
assert s2.count("(cr*cr+ci*ci).bit_length()")==1 and "H[k][a][0]" in s2
open(C+"/tao_taglia_sim.py","w").write(s2)
r=subprocess.run([sys.executable, C+"/tao_taglia_sim.py","5","2000","1024",C+"/tao_taglia_test.pkl"],capture_output=True,text=True)
print(r.returncode, r.stderr[-300:])
H=np.array(pickle.load(open(C+"/tao_taglia_test.pkl","rb"))["H"]); print(H.shape, H.sum())
for k in (2,4,6):
    h=H[k].sum(axis=(1,2)); print(k, "bits of |c|^2 ->", {s:int(v) for s,v in enumerate(h) if v})

# ── A separate Python from here: the variables above aren't in it ──
__variables__(keep=0, names="C H d h nf npairs p procs rc s t0", back=0)

# ── cell 11 · run_9vvqck3adgvhpbz85f0nd0nrn4 · succeeded ────────────────────────────────────────────
import os, sys, time, pickle, subprocess
import numpy as np
C=os.environ["CS_WORKDIR"]+"/.cache"
t0=time.time()
procs=[subprocess.Popen([sys.executable, C+"/tao_taglia_sim.py",str(2000+s),"2000000","1024",C+f"/tao_taglia_{s}.pkl"]) for s in range(4)]
rc=[p.wait() for p in procs]
print("rc",rc,"time",round(time.time()-t0),"s")
H=None; nf=0; npairs=0
for s in range(4):
    d=pickle.load(open(C+f"/tao_taglia_{s}.pkl","rb")); h=np.array(d["H"],dtype=np.int64)
    H=h if H is None else H+h; nf+=d["nfus"]; npairs+=d["npairs"]
pickle.dump(dict(H=H,npairs=npairs,nfus=nf,TMAX=1024,d=(1,0)),open(C+"/tao_taglia_somma.pkl","wb"))
print("pairs",npairs,"fuse",nf,"common free times",H.sum())

# ── A separate Python from here: the variables above aren't in it ──
__variables__(keep=0, names="C H ana c d k n ns q r s tot tv unita w", back=0)

# ── cell 12 · run_c93kjas2h7f3pbzcpbzkvfxgty · succeeded ────────────────────────────────────────────
import os, pickle, numpy as np
C=os.environ["CS_WORKDIR"]+"/.cache"
ana = r'''
import numpy as np
def tabella_taglia(H, livelli=range(2,9), stampa=print, nmin=20000):
    H=np.asarray(H,dtype=float)[:,:,0,:]     # [level][bits of |c|^2][class mod pi^6]
    odd5=H[...,1::2]; odd5=odd5[...,:16]+odd5[...,16:]
    U=[0,13,14,15]; L=[5,6,7,8]; M=[1,2,3,4,9,10,11,12]
    out={}
    for k in livelli:
        tot=H[k].sum(); totodd=odd5[k].sum()
        stampa(f"\nLEVEL {k} (3^k = {3**k}): common free times {int(tot)}")
        stampa("  |c| about | |c|/3^k | proportion | cumulative proportion | P(c odd)-1/2 ± err | TV 16 classes (active) | noise | units/3*units/others | contribution to the total TV")
        cum=0; contrib=np.zeros(16)
        qtot=odd5[k].sum(axis=0)/totodd
        for s in range(0,48):
            n=H[k][s].sum()
            if n==0: continue
            cum+=n
            o=odd5[k][s]; no=o.sum()
            if n<nmin: continue
            q=o/no if no>0 else np.full(16,np.nan); tv=0.5*np.abs(q-1/16).sum(); rum=np.sqrt(15/(2*np.pi*max(no,1)))
            # signed contribution of this band to the total deviation of the classes (projected on the total profile)
            dv=(o-no/16)/totodd; segno=np.sign(qtot-1/16); cb=0.5*(dv*segno).sum()
            g=[q[U].mean()*16,q[L].mean()*16,q[M].mean()*16]
            stampa(f"  {2**((s-0.5)/2):9.1f} | {2**((s-0.5)/2)/3**k:7.4f} | {n/tot:.4f} | {cum/tot:.4f} | {no/n-0.5:+.4f} ± {0.5/np.sqrt(n):.4f} | {tv:.4f} | {rum:.4f} | {g[0]:.3f} {g[1]:.3f} {g[2]:.3f} | {cb:+.5f}")
            out[(k,s)]=(n,cum/tot,no/n-0.5,tv,rum,cb)
        tvt=0.5*np.abs(qtot-1/16).sum()
        stampa(f"  ALL: TV = {tvt:.4f}, x 3^k = {tvt*3.0**k:.2f}")
        out[(k,'tutti')]=tvt
    return out
'''
open(C+"/tao_taglia_ana.py","w").write(ana)
ns={}; exec(ana,ns)
d=pickle.load(open(C+"/tao_taglia_test.pkl","rb"))
r=ns["tabella_taglia"](d["H"],livelli=range(3,5),nmin=300)

# ── A separate Python from here: the variables above aren't in it ──
__variables__(keep=0, names="C H d npairs ns r", back=0)

# ── cell 13 · run_h1edfmqetb9hdd1gyjy0xzkp0x · succeeded ────────────────────────────────────────────
import os, pickle, numpy as np
C=os.environ["CS_WORKDIR"]+"/.cache"
ns={}; exec(open(C+"/tao_taglia_ana.py").read(),ns)
d=pickle.load(open(C+"/tao_taglia_somma.pkl","rb"))
print("pairs",d["npairs"],"fuse",d["nfus"])
r=ns["tabella_taglia"](d["H"],livelli=range(3,9),nmin=100000)

