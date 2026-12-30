#!/usr/bin/env python3
# Claude Science — the python cells of one conversation, exported 2026-12-30 01:09 UTC
# assembled by Claude Science from its record of each cell (the cell's code as read back after it ran) — the code that RAN, nothing re-derived but for ACCOUNT-ID-REMOVED, which stands for an account's folder in a path, and for a cell marked kept, which stands indented inside try/except and ends with the statement that failed; run it top to bottom in one interpreter
# In this repository the comments and the printed text are translated from Italian into English; the statements are unchanged.

# ── cell 1 · run_rrfj0pj36w022jas9zxn671b2a · succeeded ─────────────────────────────────────────────

import os, sys, time, importlib, math
src='''# Collatz-type map on the Gaussian integers. T(z)=z/(1+i) if (1+i) divides z; otherwise 3z+u, u the unit with u = z mod (1+i)^3.
import random
WA=(1<<130)+987654321; WB=(1<<129)+123456789      # "generic" part of the representatives
def passo(a,b):
    if (a+b)&1:
        s=1 if (a+b)&3==1 else -1
        return (3*a+s,3*b,1) if a&1 else (3*a,3*b+s,1)
    return ((a+b)>>1,(b-a)>>1,0)
def fondi_bil(a,b,da,db,kmax):
    """z=a+bi and z+d. Returns (k,n,e): balanced merging (same number of divisions e) at step n,
    decided by the first k digits of z in base 1+i alone. k=0: not decided within kmax. k=-1: unbalanced coincidence."""
    c,d=a+da,b+db; e=g=0; need=0; n=0
    while True:
        if a==c and b==d: return (need,n,e) if e==g else (-1,n,e)
        need=max(need,e+(3 if (a+b)&1 else 1),g+(3 if (c+d)&1 else 1))
        if need>kmax: return (0,n,e)
        a,b,o=passo(a,b); e+=1-o
        c,d,o=passo(c,d); g+=1-o
        n+=1
def esatto(arg):
    K,da,db,lo,hi=arg; R=1<<(K//2); cnt=[0]*(K+2)
    for a in range(lo,hi):
        for b in range(R):
            cnt[fondi_bil(a+R*WA,b+R*WB,da,db,K)[0]]+=1
    return cnt
def testimone(arg):
    da,db,J=arg; R=1<<J; best=None; tot=0
    for a in range(R):
        for b in range(R):
            k,n,e=fondi_bil(a+R*WA,b+R*WB,da,db,2*J)
            if k>0:
                tot+=1
                if best is None or (k,n)<best[:2]: best=(k,n,a,b)
    return (da,db),best,tot/R/R
def simula_bil(arg):
    seed,K,n,da,db=arg; r=random.Random(seed)
    return [fondi_bil(r.getrandbits(K),r.getrandbits(K),da,db,2*K)[0] for _ in range(n)]
'''
W=os.environ["CS_WORKDIR"]; open(W+"/gauss_prova.py","w").write(src)
sys.path.insert(0,W); import gauss_prova as gp; importlib.reload(gp)
import multiprocessing as mp, numpy as np
from collections import Counter
passo=lambda z: gp.passo(*z)[:2]
G=range(-40,41)
# L1: 3z+u divisible by (1+i)^3; u = z mod (1+i)^3
def val(a,b):
    v=0
    while (a+b)%2==0 and (a,b)!=(0,0): a,b=(a+b)//2,(b-a)//2; v+=1
    return v
ok1=all(val(*passo((a,b)))>=3 for a in G for b in G if (a+b)%2)
ok1b=all(val(passo((a,b))[0]-4*a,passo((a,b))[1]-4*b)>=3 for a in G for b in G if (a+b)%2)   # (3z+u)-4z = u-z
print("L1 at least 3 divisions:",ok1,"| u = z mod (1+i)^3:",ok1b)
# L2: exact distribution of the number of divisions on the odd classes mod (1+i)^16
R=256; c=Counter(val(*passo((a+R*gp.WA,b+R*gp.WB))) for a in range(R) for b in range(R) if (a+b)%2); tot=sum(c.values())
print("L2 divisions: proportion",{k:c[k]/tot for k in range(3,12)})
# L3: symmetries
rot=lambda z:(-z[1],z[0]); con=lambda z:(z[0],-z[1])
print("L3 T(iz)=iT(z):",all(passo(rot((a,b)))==rot(passo((a,b))) for a in G for b in G),
      "| odd T(conj z)=conj T(z):",all(passo(con((a,b)))==con(passo((a,b))) for a in G for b in G if (a+b)%2),
      "| even T(conj z)=-i conj T(z):",all(passo(con((a,b)))==rot(rot(rot(con(passo((a,b)))))) for a in G for b in G if (a+b)%2==0))
# T5: z = 2 + (4+4i)w and z = 5 + (4+4i)w
def T3(z):
    for _ in range(3): z=passo(z)
    return z
ok=True
for p in range(-25,26):
    for q in range(-25,26):
        w=(p,q); m=(4*p-4*q,4*p+4*q); t=(6*p+6*q,6*q-6*p)        # (4+4i)w and (6-6i)w
        for r0,c0 in ((2,-4),(5,-8)):
            z=(r0+m[0],m[1]); ok&= T3(z)==T3((z[0]+1,z[1]))==(t[0],c0+t[1])
print("T5 closed form checked on 51x51 values of w:",ok)
# cycles
def giro(z):
    z=passo(z)
    while (z[0]+z[1])%2==0: z=passo(z)
    return z
fin={}; cyc={}
Rr=500
for a in range(-Rr,Rr+1):
    for b in range(-Rr,Rr+1):
        if (a+b)%2==0: continue
        z=(a,b); path=[]; pos={}
        while z not in fin and z not in pos: pos[z]=len(path); path.append(z); z=giro(z)
        if z in fin: lab=fin[z]
        else:
            cc=path[pos[z]:]; lab=min(cc,key=lambda w:(w[0]**2+w[1]**2,w)); cyc[lab]=cc
        for w in path: fin[w]=lab
cn=Counter(fin[a,b] for a in range(-Rr,Rr+1) for b in range(-Rr,Rr+1) if (a+b)%2)
def Tlen(z):
    n=1; w=passo(z)
    while w!=z: w=passo(w); n+=1
    return n
print("cycles:",len(cyc),"starting points",sum(cn.values()))
for l,cc in sorted(cyc.items(),key=lambda t:-cn[t[0]]): print("  ",l,"rounds",len(cc),"steps",Tlen(l),"proportion %",round(100*cn[l]/sum(cn.values()),3),"max |z|^2",max(x*x+y*y for x,y in cc))
ctx=mp.get_context("fork"); t=time.time()
with ctx.Pool(4) as pool:
    EX={}
    for dd in ((1,0),(1,1)):
        K=20; R=1<<10; cnt=np.sum(pool.map(gp.esatto,[(K,*dd,i,i+32) for i in range(0,R,32)]),axis=0)
        EX[dd]=np.cumsum(cnt[1:K+1])/R**2; print("exact d",dd,"unbalanced coincidences:",int(cnt[-1]),[(k,round(100*EX[dd][k-1],4)) for k in range(4,K+1)],round(time.time()-t,1),"s",flush=True)
    ds=[(x,y) for x in range(0,9) for y in range(0,x+1) if (x,y)!=(0,0)]+[(0,1),(-1,0),(1,-1),(1,2),(2,-1),(-3,2)]
    TS=pool.map(gp.testimone,[(x,y,7) for x,y in ds],chunksize=1)
    for d,b,f in TS: print("d",d,"smallest k,steps,a,b:",b,"proportion at k=14 %",round(100*f,3))
    print(round(time.time()-t,1),"s",flush=True)
    sm=np.array([x for r in pool.map(gp.simula_bil,[(s,16384,10,1,0) for s in range(3000,3200)],chunksize=1) for x in r])
print("balanced sim n",len(sm),"unbalanced",int((sm<0).sum()),round(time.time()-t,1),"s")
for k in 2**np.arange(4,16):
    q=np.mean((sm>0)&(sm<=k)); print(k,round(100*q,2),"+-",round(196*(q*(1-q)/len(sm))**.5,2),"rest*sqrt(k)",round((1-q)*k**.5,2))
np.save(W+"/.cache/gauss_sim_bil.npy",sm)

# ── cell 2 · run_j24qmqc6x9eshr28ckc75pf3q0 · succeeded ─────────────────────────────────────────────

def val3(a,b):   # True if (1+i)^3 divides a+bi (zero included)
    for _ in range(3):
        if (a+b)%2: return False
        a,b=(a+b)//2,(b-a)//2
    return True
print("u = z mod (1+i)^3 for every odd z:",all(val3(passo((a,b))[0]-4*a,passo((a,b))[1]-4*b) for a in G for b in G if (a+b)%2))
print("u is a unit:",all((passo((a,b))[0]-3*a,passo((a,b))[1]-3*b) in ((1,0),(-1,0),(0,1),(0,-1)) for a in G for b in G if (a+b)%2))
t=time.time()
def cerca(args):
    da,db=args
    for J in (8,9,10):
        R=1<<J
        # candidate classes: it is enough to search, not to count
        import itertools
        for a in range(R):
            for b in range(R):
                k,n,e=gp.fondi_bil(a+R*gp.WA,b+R*gp.WB,da,db,2*J)
                if k>0: return (da,db),(k,n,a,b)
    return (da,db),None
open(W+"/gauss_cerca.py","w").write('''import gauss_prova as gp
def cerca(args):
    da,db=args
    for J in (8,9,10):
        R=1<<J
        for a in range(R):
            for b in range(R):
                k,n,e=gp.fondi_bil(a+R*gp.WA,b+R*gp.WB,da,db,2*J)
                if k>0: return (da,db),(k,n,a,b)
    return (da,db),None
''')
import gauss_cerca as gc; importlib.reload(gc)
with ctx.Pool(4) as pool:
    for d,b in pool.map(gc.cerca,[(7,2),(7,6),(8,1),(8,7)],chunksize=1): print("d",d,"witness (k,steps,a,b):",b)
print(round(time.time()-t,1),"s")
# explicit examples of the witnesses: direct check on small numbers of the class
def fus(z,d,nmax=60):
    x,y=z,(z[0]+d[0],z[1]+d[1])
    for n in range(nmax+1):
        if x==y: return n,x
        x,y=passo(x),passo(y)
print("d=1+i, z=2+2i+64w, w=1:",fus((66,2),(1,1)),"| d=2, z=2+8i+128:",fus((130,8),(2,0)))
print("f_k(1) exact k=5..20:",[round(100*v,3) for v in EX[(1,0)][4:]])
print("f_k(1+i) exact k=6..20:",[round(100*v,3) for v in EX[(1,1)][5:]])

# ── cell 3 · run_7qxvt9mf889berx9jaybj1j2k7 · succeeded ─────────────────────────────────────────────

import os, sys, time, importlib, random
from collections import Counter
W=os.environ["CS_WORKDIR"]; sys.path.insert(0,W)
import gauss_prova as gp; importlib.reload(gp)
import multiprocessing as mp, numpy as np
passo=lambda z: gp.passo(*z)[:2]
# 1. minimal classes: d=1 mod (1+i)^5, d=1+i mod (1+i)^6  (representatives with parts in 0..7)
for dd,K in (((1,0),5),((1,1),6)):
    R=8; cl=[]
    for a in range(R):
        for b in range(R):
            k,n,e=gp.fondi_bil(a+R*gp.WA*2,b+R*gp.WB*2,*dd,K)
            if k>0: cl.append((a,b,k,n))
    print("d",dd,"k<=",K,"classes (a,b mod 8, k, steps):",cl)
# closed form for d=1+i: z = r + 8w
def Tn(z,n):
    for _ in range(n): z=passo(z)
    return z
for r0 in [(a,b) for a in range(8) for b in range(8) if gp.fondi_bil(a+16*gp.WA,b+16*gp.WB,1,1,6)[0]>0]:
    base=Tn(r0,4); ok=True; coef=None
    for p in range(-6,7):
        for q in range(-6,7):
            z=(r0[0]+8*p,r0[1]+8*q); t1=Tn(z,4); t2=Tn((z[0]+1,z[1]+1),4); ok&=(t1==t2)
    # coefficient: T^4(r+8w)-T^4(r) for w=1 and w=i
    c1=tuple(np.subtract(Tn((r0[0]+8,r0[1]),4),base)); ci=tuple(np.subtract(Tn((r0[0],r0[1]+8),4),base))
    print("d=1+i class",r0,"T^4(z)=T^4(z+1+i) on 169 w:",ok,"| T^4(r)=",base,"| T^4(r+8)-T^4(r)=",c1,"| T^4(r+8i)-T^4(r)=",ci)
# 2. chain of the pair: D = difference of the numbers of divisions, b = y - x when D is back to 0
src='''import random
from gauss_prova import passo
def catena(arg):
    seed,K,n=arg; r=random.Random(seed); out=[]
    for _ in range(n):
        a,b=r.getrandbits(K),r.getrandbits(K); c,d=a+1,b; e=g=0; need=0; st=0; prevD=0; rit=[]; maxD=0; fuso=0
        while True:
            if a==c and b==d: fuso=1; break
            need=max(need,e+(3 if (a+b)&1 else 1),g+(3 if (c+d)&1 else 1))
            if need>2*K: break
            a,b,o=passo(a,b); e+=1-o
            c,d,o=passo(c,d); g+=1-o
            st+=1; D=e-g
            if abs(D)>maxD: maxD=abs(D)
            if D==0 and prevD!=0: rit.append(max(abs(a-c),abs(b-d)).bit_length())
            prevD=D
        out.append((fuso,st,need,maxD,rit))
    return out
'''
open(W+"/gauss_catena.py","w").write(src); import gauss_catena as gcat; importlib.reload(gcat)
ctx=mp.get_context("fork"); t=time.time()
with ctx.Pool(4) as pool: res=[x for r in pool.map(gcat.catena,[(s,2048,10) for s in range(7000,7080)],chunksize=1) for x in r]
print("chain: pairs",len(res),"fuse",sum(x[0] for x in res),round(time.time()-t,1),"s")
rit=np.array([v for x in res for v in x[4]]); nr=np.array([len(x[4]) for x in res]); mD=np.array([x[3] for x in res])
print("returns to D=0 in all:",len(rit),"| per pair: median",np.median(nr),"mean",round(nr.mean(),1),"max",nr.max())
print("bits of |b| at the returns: quantiles 50,90,99,99.9,max:",[int(v) for v in np.quantile(rit,[.5,.9,.99,.999,1])])
print("proportion of returns with |b|<2^k: ",{k:round(float(np.mean(rit<=k)),4) for k in (2,4,6,8,12,16,24,32)})
print("max|D| per pair: quantiles 50,90,99,max:",[int(v) for v in np.quantile(mD,[.5,.9,.99,1])])
fz=np.array([x[0] for x in res]); print("returns per merged pair vs not: median",np.median(nr[fz==1]),np.median(nr[fz==0]) if (fz==0).any() else None)
np.save(W+"/.cache/gauss_catena_rit.npy",rit)
# 3. cycle quoted by a web page (2-8i, -48+4i, -43-35i): which rule?
def passoA(z):
    a,b=z
    return ((a+b)//2,(b-a)//2) if (a+b)%2==0 else (3*a+1,3*b)
for nome,f in (("3z+1 (rule A)",passoA),("3z+u (the rule of the paper)",passo)):
    for z0 in ((2,-8),(-48,4),(-43,-35)):
        z=z0; per=None
        for n in range(1,400):
            z=f(z)
            if z==z0: per=n; break
            if abs(z[0])+abs(z[1])>10**12: break
        print(nome,z0,"period:",per)

# ── cell 4 · run_5jbxyv0ant319c3f2p30p4hqwf · succeeded ─────────────────────────────────────────────

import os, sys, time, importlib, random
from collections import Counter
W=os.environ["CS_WORKDIR"]; sys.path.insert(0,W); os.makedirs(W+"/.cache",exist_ok=True)
import gauss_prova as gp; importlib.reload(gp)
import multiprocessing as mp, numpy as np
passo=lambda z: gp.passo(*z)[:2]
t0=time.time()
# A. independence of two consecutive rounds: exact count on the odd classes mod (1+i)^18
def giro_v(z):
    z=passo(z); v=0
    while (z[0]+z[1])%2==0: z=passo(z); v+=1
    return z,v
R=1<<9; c2=Counter(); n=0
for a in range(R):
    for b in range(R):
        if (a+b)&1:
            z,v1=giro_v((a+R*gp.WA,b+R*gp.WB)); z,v2=giro_v(z)
            if v1<=6 and v2<=6: c2[v1,v2]+=1
            n+=1
dev=max(abs(c2[v1,v2]/n-2.0**-(v1-2)*2.0**-(v2-2)) for v1 in range(3,7) for v2 in range(3,7))
print("A. two rounds, odd classes:",n,"| proportion (3,3),(3,4),(4,3),(5,6):",[c2[k]/n for k in ((3,3),(3,4),(4,3),(5,6))],"| largest deviation from the product for v1,v2 in 3..6:",dev,round(time.time()-t0,1),"s",flush=True)
# B. locality lemma: T^n(z+pi^k t) = T^n(z) + 3^m pi^(k-e) t  (direct check, exact arithmetic)
def mulpi(z,r):   # z * (1+i)^r
    a,b=z
    for _ in range(r): a,b=a-b,a+b
    return a,b
rnd=random.Random(11); okB=True; nB=0
for _ in range(4000):
    z=(rnd.getrandbits(200),rnd.getrandbits(200)); n=rnd.randint(1,120)
    x=z; e=m=0; need=0
    for _ in range(n):
        odd=(x[0]+x[1])&1; need=max(need,e+(3 if odd else 1)); x=passo(x); e+=1-odd; m+=odd
    k=need+rnd.randint(0,3); t=(rnd.randint(-10**6,10**6),rnd.randint(-10**6,10**6))
    s=mulpi(t,k); y=(z[0]+s[0],z[1]+s[1])
    for _ in range(n): y=passo(y)
    w=mulpi(t,k-e); okB&= y==(x[0]+3**m*w[0],x[1]+3**m*w[1]); nB+=1
print("B. locality lemma checked on",nB,"random cases:",okB,flush=True)
# C. return states of the pair: values of b = y - x when D is back to 0
src='''import random
from collections import Counter
from gauss_prova import passo
def ritorni(arg):
    seed,K,n=arg; r=random.Random(seed); cnt=Counter(); fus=Counter(); tot=0
    for _ in range(n):
        a,b=r.getrandbits(K),r.getrandbits(K); c,d=a+1,b; e=g=0; need=0; prevD=0; last=(1,0)
        while True:
            if a==c and b==d: fus[last]+=1; break
            need=max(need,e+(3 if (a+b)&1 else 1),g+(3 if (c+d)&1 else 1))
            if need>2*K: break
            a,b,o=passo(a,b); e+=1-o
            c,d,o=passo(c,d); g+=1-o
            D=e-g
            if D==0 and prevD!=0 and (a,b)!=(c,d): last=(c-a,d-b); cnt[last]+=1
            prevD=D
        tot+=1
    return cnt,fus,tot
'''
open(W+"/gauss_ritorni.py","w").write(src); import gauss_ritorni as gr; importlib.reload(gr)
ctx=mp.get_context("fork")
with ctx.Pool(4) as pool:
    out=pool.map(gr.ritorni,[(s,1024,25) for s in range(9000,9160)],chunksize=1)
cnt=Counter(); fus=Counter(); tot=0
for c,f,t in out: cnt.update(c); fus.update(f); tot+=t
nr=sum(cnt.values()); print("C. pairs",tot,"fuse",sum(fus.values()),"| returns to D=0 not merged:",nr,"| distinct values of b:",len(cnt),round(time.time()-t0,1),"s")
nrm=Counter(); 
for (x,y),v in cnt.items(): nrm[x*x+y*y]+=v
print("   proportion by |b|^2:",[(k,round(v/nr,4)) for k,v in sorted(nrm.items())])
print("   the 12 most frequent values:",[(k,round(v/nr,4)) for k,v in cnt.most_common(12)])
print("   max |b|^2:",max(nrm),"| mergings by last state (b initial = 1 if no return):",[(k,v) for k,v in fus.most_common(8)])
import pickle; pickle.dump((cnt,fus,tot),open(W+"/.cache/gauss_ritorni.pkl","wb"))
# D. exact count at 24 digits for d=1 (16,777,216 classes)
K=24; R=1<<12; t1=time.time()
with ctx.Pool(4) as pool:
    cn=np.sum(pool.map(gp.esatto,[(K,1,0,i,i+64) for i in range(0,R,64)],chunksize=1),axis=0)
f24=np.cumsum(cn[1:K+1])/R**2
print("D. exact d=1, k=21..24 (%):",[round(100*float(v),4) for v in f24[20:]],"| k=20:",round(100*float(f24[19]),4),"| unbalanced:",int(cn[-1]),round(time.time()-t1,1),"s")
np.save(W+"/.cache/gauss_esatto24.npy",cn)

# ── cell 5 · run_8h1sntzf3tx9z49ew8mxqm78q1 · succeeded ─────────────────────────────────────────────

import os, sys, time, importlib
W=os.environ["CS_WORKDIR"]; sys.path.insert(0,W)
src='''import random, math
# division time: one step V = (3z+u if needed) followed by ONE division by 1+i
def vstep(a,b):
    o=(a+b)&1
    if o:
        s=1 if (a+b)&3==1 else -1
        if a&1: a,b=3*a+s,3*b
        else: a,b=3*a,3*b+s
    return (a+b)>>1,(b-a)>>1,o
def livello(arg):
    seed,K,n=arg; r=random.Random(seed); out=[]
    for _ in range(n):
        a,b=r.getrandbits(K),r.getrandbits(K); c,d=a+1,b; k=0; eps=[]; kk=[]; us=[]; t=0; fuso=0; tipi=[0,0,0]
        while t<2*K-8:
            if a==c and b==d and k==0: fuso=1; break
            a,b,o1=vstep(a,b); c,d,o2=vstep(c,d); t+=1
            if o1!=o2: eps.append(o2-o1); kk.append(k); k+=o2-o1; tipi[0]+=1
            elif o1: tipi[1]+=1
            else: tipi[2]+=1
            if t%16==0:
                p=3**abs(k)
                ca,cb=(c-p*a,d-p*b) if k>=0 else (a-p*c,b-p*d)
                m=max(abs(ca),abs(cb))
                us.append((math.log2(m)-abs(k)*math.log2(3)) if m else -99.0)
        out.append((fuso,t,eps,kk,us,tipi))
    return out
'''
open(W+"/gauss_livello.py","w").write(src); import gauss_livello as gl; importlib.reload(gl)
import multiprocessing as mp, numpy as np
ctx=mp.get_context("fork"); t0=time.time()
with ctx.Pool(4) as pool: res=[x for r in pool.map(gl.livello,[(s,768,6) for s in range(100,200)],chunksize=1) for x in r]
print("pairs",len(res),"merged (same value, level 0)",sum(x[0] for x in res),round(time.time()-t0,1),"s")
tip=np.sum([x[5] for x in res],axis=0); print("steps: mixed",int(tip[0]),"both odd",int(tip[1]),"both even",int(tip[2]),"| proportion mixed",round(tip[0]/tip.sum(),4))
E=np.concatenate([np.array(x[2]) for x in res if len(x[2])]); Kb=np.concatenate([np.array(x[3]) for x in res if len(x[3])])
print("increments at the mixed steps:",len(E),"| mean",round(float(E.mean()),4))
out_=E*np.sign(Kb); nz=Kb!=0
print("proportion of mixed steps that move away from 0 (starting level different from 0):",round(float(np.mean(out_[nz]>0)),4),"of",int(nz.sum()))
for lev in (1,2,3,4,6,8,12):
    s=np.abs(Kb)==lev
    if s.sum()>200: print("   |k| =",lev,": moves away",round(float(np.mean(out_[s]>0)),4),"n",int(s.sum()))
# correlation between consecutive mixed increments within the same pair
c1=[];c2=[];c3=[]
for x in res:
    e=np.array(x[2])
    if len(e)>5: c1.append(e[:-1]*e[1:]); c2.append(e[:-2]*e[2:]); c3.append(e[:-3]*e[3:])
print("correlation at distance 1,2,3:",[round(float(np.concatenate(c).mean()),4) for c in (c1,c2,c3)])
U=np.concatenate([np.array(x[4]) for x in res if len(x[4])]); U=U[U>-90]
print("log2(|c|/3^|k|): quantiles 1,50,90,99,99.9,max:",[round(float(v),2) for v in np.quantile(U,[.01,.5,.9,.99,.999,1])],"| mean of (|c|/3^|k|)^(1/8):",round(float(np.mean(2**(U/8))),3))
mk=np.array([max(np.abs(np.array(x[3])).max() if len(x[3]) else 0,0) for x in res]); print("max |k| per pair: quantiles 50,90,99,max",[int(v) for v in np.quantile(mk,[.5,.9,.99,1])])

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
__variables__(keep=0, names="W _ a b c con d e f giro k m mulpi n need nome nrm ok p passo q range rnd s t0 w x z", back=0)

# ── cell 6 · run_00tpvwtcg8bwh7n8krs1ecmer6 · succeeded ─────────────────────────────────────────────

import os, sys, time, random, math
from collections import deque
W=os.environ["CS_WORKDIR"]; sys.path.insert(0,W)
import gauss_prova as gp
t0=time.time()
UN=[(1,0),(-1,0),(0,1),(0,-1)]
def par(z): return (z[0]+z[1])&1
def divpi(z): return ((z[0]+z[1])>>1,(z[1]-z[0])>>1)
def mulpi(z,r=1):
    a,b=z
    for _ in range(r): a,b=a-b,a+b
    return a,b
def unit(z):
    a,b=z; s=1 if (a+b)&3==1 else -1
    return (s,0) if a&1 else (0,s)
def vstep(z):                                   # step in division time: 3z+u if needed, then ONE division
    if par(z):
        u=unit(z); return divpi((3*z[0]+u[0],3*z[1]+u[1])),1
    return divpi(z),0
def nrm(z): return z[0]*z[0]+z[1]*z[1]
def multiplo(z,j):
    for _ in range(j):
        if par(z): return False
        z=divpi(z)
    return True
def giro(d):                                    # 3d+u(d) = pi^N * S, S odd
    u=unit(d); z=(3*d[0]+u[0],3*d[1]+u[1]); N=0
    while not par(z): z=divpi(z); N+=1
    return N,z
def Rid(d,u):
    N,S=giro(d); return divpi((S[0]-u[0],S[1]-u[1]))
_c={}
def primo_u(d):                                 # first unit of a shortest chain of reductions from d (odd) to 0
    if d in _c: return _c[d]
    prev={d:None}; q=deque([d]); found=None
    while q and found is None:
        z=q.popleft()
        opts=[(u,Rid(z,u)) for u in UN] if par(z) else [(None,divpi(z))]
        for u,r in opts:
            if r==(0,0): found=(z,u); break
            if r not in prev: prev[r]=(z,u); q.append(r)
    assert found is not None, d
    node,uf=found
    while prev[node] is not None: node,uf=prev[node]
    _c[d]=uf; return uf
def scegli(d):
    N,S=giro(d)
    if S in UN: return S
    if nrm(d)<=400: return primo_u(d)
    return min(UN,key=lambda u: nrm((S[0]-u[0],S[1]-u[1])))
class Conflitto(Exception): pass
class Stato:
    def __init__(s,a,b,ma=0,mb=0):
        s.z=a; s.a=a; s.b=b; s.ma=ma; s.mb=mb; s.pa=0; s.pb=0; s.t=0; s.L=0
    def estendi1(s):                            # changes digit L of the starting point: locality lemma
        p=mulpi((1,0),s.L-s.t); fa=3**s.ma; fb=3**s.mb
        s.a=(s.a[0]+fa*p[0],s.a[1]+fa*p[1]); s.b=(s.b[0]+fb*p[0],s.b[1]+fb*p[1])
        q=mulpi((1,0),s.L); s.z=(s.z[0]+q[0],s.z[1]+q[1]); s.L+=1
    def voglio(s,quale,rho,j):                  # imposes (current number) = rho mod pi^j by choosing digits not read yet
        for i in range(1,j+1):
            n=s.a if quale=='a' else s.b
            dz=(n[0]-rho[0],n[1]-rho[1])
            if s.L-s.t>=i:
                if not multiplo(dz,i): raise Conflitto()
            elif multiplo(dz,i): s.L+=1
            else:
                s.estendi1(); n=s.a if quale=='a' else s.b
                if not multiplo((n[0]-rho[0],n[1]-rho[1]),i): raise Conflitto()
    def passo(s):
        s.L=max(s.L,s.t+(3 if par(s.a) else 1),s.t+(3 if par(s.b) else 1))
        s.a,oa=vstep(s.a); s.b,ob=vstep(s.b); s.ma+=oa; s.mb+=ob
        s.pa=2 if oa else max(s.pa-1,0); s.pb=2 if ob else max(s.pb-1,0); s.t+=1
def stato_kc(st):
    if st.mb>=st.ma: A,B,k,pA,pB='a','b',st.mb-st.ma,st.pa,st.pb
    else: A,B,k,pA,pB='b','a',st.ma-st.mb,st.pb,st.pa
    zA=getattr(st,A); zB=getattr(st,B); f=3**k
    return A,B,k,pA,pB,(zB[0]-f*zA[0],zB[1]-f*zA[1])
def assorbi(st,maxpassi=6000):
    fine=st.t+maxpassi; salta=0
    while not (st.a==st.b and st.ma==st.mb):
        if st.t>fine: return False
        if salta>0: st.passo(); salta-=1; continue
        A,B,k,pA,pB,c=stato_kc(st)
        if k==0:
            if not par(c): st.voglio(A,(0,0),1); st.passo()
            else:
                if pA>0: e,dl=A,c
                elif pB>0: e,dl=B,(-c[0],-c[1])
                else: e,dl=A,c
                N,S=giro(dl); u=scegli(dl)
                st.voglio(e,mulpi(u,N),N+3); salta=N+1
        elif pA>0: st.passo()
        elif c==(0,0):
            if pB==0: st.voglio(A,(1,0),3)
            st.passo()
        elif not par(c): st.voglio(A,(0,0),1); st.passo()
        else:
            uc=unit(c); sg=1 if (k-1)%2==0 else -1
            st.voglio(A,(sg*uc[0],sg*uc[1]),3); st.passo()
    return True
def verifica(x,k,c,T):                          # independent check, without the construction
    a=x; f=3**k; b=(f*x[0]+c[0],f*x[1]+c[1]); ma=0; mb=k
    for _ in range(T):
        a,o=vstep(a); ma+=o; b,o=vstep(b); mb+=o
    return a==b and ma==mb
rnd=random.Random(2026)
def big(bits): return (rnd.getrandbits(bits),rnd.getrandbits(bits))
def prova_kc(k,c,pa0=0,pb0=0,bits=64):
    A0=big(bits); f=3**k; st=Stato(A0,(f*A0[0]+c[0],f*A0[1]+c[1]),0,k)
    try:
        st.voglio('a',(0,0),pa0); st.voglio('b',(0,0),pb0)
    except Conflitto: return None                # impossible memory for this (k,c)
    st.pa=pa0; st.pb=pb0
    try: ok=assorbi(st)
    except Conflitto: return ('conflitto',k,c,pa0,pb0)
    if not ok: return ('non assorbito',k,c,pa0,pb0)
    r=big(40); q=mulpi(r,st.L); x=(st.z[0]+q[0],st.z[1]+q[1])
    if not verifica(x,k,c,st.t): return ('verifica fallita',k,c,pa0,pb0)
    if not (multiplo(x,pa0) and multiplo((f*x[0]+c[0],f*x[1]+c[1]),pb0)): return ('memoria violata',k,c,pa0,pb0)
    return (st.L,st.t)
def riassunto(nome,ris,pesi):
    bad=[r for r in ris if r is not None and isinstance(r[0],str)]; good=[(r,w) for r,w in zip(ris,pesi) if r is not None and not isinstance(r[0],str)]
    imp=sum(1 for r in ris if r is None)
    print(f"{nome}: cases {len(ris)-imp} | succeeded {len(good)} | failed {len(bad)} | max digits {max(r[0] for r,w in good)} | max steps {max(r[1] for r,w in good)} | max digits/(|k|+log2(2+|c|)) = {max(r[0]/w for r,w in good):.2f}")
    if bad: print("   failed examples:",bad[:5])
    return good
peso=lambda k,c: abs(k)+math.log2(2+math.sqrt(nrm(c)))
# A. level 0, clean states: all the distances in the square [-40,40] and 300 random distances up to 80 bits
casi=[(0,(a,b)) for a in range(-40,41) for b in range(-40,41) if (a,b)!=(0,0)]
gA=riassunto("A1. level 0, d with parts between -40 and 40",[prova_kc(k,c) for k,c in casi],[peso(k,c) for k,c in casi])
casi=[]
for B in (10,20,40,80):
    for _ in range(75):
        d=(rnd.getrandbits(B)-2**(B-1),rnd.getrandbits(B)-2**(B-1))
        if d!=(0,0): casi.append((0,d))
gA2=riassunto("A2. level 0, random d up to 80 bits",[prova_kc(k,c) for k,c in casi],[peso(k,c) for k,c in casi])
print("   time",round(time.time()-t0,1),"s")
# B. level k>=1, clean states
casi=[(k,(a,b)) for k in range(1,9) for a in range(-10,11) for b in range(-10,11)]
riassunto("B1. levels 1..8, c with parts between -10 and 10 (c = 0 included)",[prova_kc(k,c) for k,c in casi],[peso(k,c) for k,c in casi])
casi=[]
for _ in range(400):
    k=rnd.randint(1,40); m=8*3**k; casi.append((k,(rnd.randint(-m,m),rnd.randint(-m,m))))
riassunto("B2. levels up to 40, random c up to 8*3^k",[prova_kc(k,c) for k,c in casi],[peso(k,c) for k,c in casi])
print("   time",round(time.time()-t0,1),"s")
# C. states with pending digits (memory): every possible combination
casi=[(k,(a,b),pa,pb) for k in range(0,6) for a in range(-6,7) for b in range(-6,7) for pa in range(3) for pb in range(3) if not (k==0 and (a,b)==(0,0))]
riassunto("C. levels 0..5, c between -6 and 6, 9 memories",[prova_kc(k,c,pa,pb) for k,c,pa,pb in casi],[peso(k,c) for k,c,pa,pb in casi])
print("   time",round(time.time()-t0,1),"s")
# D. true states: pair (z, z+1) stopped at a random time, then continued with the construction
ris=[]; pesi=[]; liv=[]; gia=0; bad=[]
for _ in range(2000):
    z=big(256); st=Stato(z,(z[0]+1,z[1])); tstop=rnd.randint(1,300); fuso=False
    for _ in range(tstop):
        st.passo()
        if st.a==st.b and st.ma==st.mb: fuso=True; break
    if fuso: gia+=1; continue
    L0=st.L; t_in=st.t; A,B,k,pA,pB,c=stato_kc(st)
    try: ok=assorbi(st)
    except Conflitto: bad.append(('conflitto',k,pA,pB)); continue
    if not ok: bad.append(('non assorbito',k,pA,pB)); continue
    if not multiplo((st.z[0]-z[0],st.z[1]-z[1]),L0): bad.append(('read digits changed',k)); continue
    r=big(40); q=mulpi(r,st.L); x=(st.z[0]+q[0],st.z[1]+q[1])
    need,n,e=gp.fondi_bil(x[0],x[1],1,0,st.L)       # original definition: same step T, same divisions
    if not (0<need<=st.L): bad.append(('check with T failed',k,need,st.L)); continue
    ris.append((st.L-L0,st.t-t_in)); pesi.append(peso(k,c)); liv.append(k)
print(f"D. true states from pairs (z, z+1) with 256 bits: tried {2000-gia} (another {gia} already merged before the stop) | succeeded {len(ris)} | failed {len(bad)}")
print(f"   level at the stop: largest {max(liv)}, median {sorted(liv)[len(liv)//2]} | digits added: median {sorted(r[0] for r in ris)[len(ris)//2]}, largest {max(r[0] for r in ris)} | max digits/(|k|+log2(2+|c|)) = {max(r[0]/w for r,w in zip(ris,pesi)):.2f}")
if bad: print("   failed examples:",bad[:8])
# length of the word at level 0 as a function of the size of d
xs=[(math.log2(2+math.sqrt(nrm(c))),r[0]) for (r,w),(k,c) in zip(gA2,casi[:0] or [(0,(0,0))]*0)] if False else None
for B,lo in ((10,0),(20,75),(40,150),(80,225)):
    sub=[r for r,w in gA2[lo:lo+75]] if len(gA2)>=300 else []
    if sub: print(f"   d with {B} bits: digits of the word, mean {sum(r[0] for r in sub)/len(sub):.0f}, largest {max(r[0] for r in sub)}")
print("total time",round(time.time()-t0,1),"s")

# ── A separate Python from here: the variables above aren't in it ──
__variables__(keep=0, names="_ a b c casi con d divpi e f fuso k lo n nome p par q r range rnd s t t0 tot unit v vstep x xs y z", back=0)

# ── cell 7 · run_ep96vsc02ffbd5x40qtdayqx7k · succeeded ─────────────────────────────────────────────

import random, math, time
from collections import Counter, defaultdict
t0=time.time()
def par(z): return (z[0]+z[1])&1
def divpi(z): return ((z[0]+z[1])>>1,(z[1]-z[0])>>1)
def unit(z):
    a,b=z; s=1 if (a+b)&3==1 else -1
    return (s,0) if a&1 else (0,s)
def vstep(z):                                    # division time: 3z+u if needed, then one division
    if par(z):
        u=unit(z); return divpi((3*z[0]+u[0],3*z[1]+u[1])),1
    return divpi(z),0
R2=math.sqrt(2.0); LN3=math.log(3.0); LN2=math.log(2.0)
rnd=random.Random(30122026)
BITS=512; TMAX=900; NP=3000
dl=Counter(); dl_prev=defaultdict(Counter); same_nonzero=0; same_n=0; dur=[]; seqs=[]
attese=defaultdict(list)                         # steps between the end of an active excursion and the next active time, by class of level
viol=0; nstep=0; maxratio=0.0; n_lib0=[]; Pvals=[]; nvals=[]
def classe(k):
    k=abs(k)
    if k==0: return "level 0"
    if k&1: return "odd level"
    v=0
    while k%2==0: k//=2; v+=1
    return "even level, 2^%d divides it"%min(v,3) + ("" if v<3 else " or more")
assorbite=0
for _ in range(NP):
    z=(rnd.getrandbits(BITS),rnd.getrandbits(BITS)); a=z; b=(z[0]+1,z[1]); ma=mb=pa=pb=0; Px=Py=0.0; t=0
    aperto=None; seq=[]; fine_ultima=None; fuso=False; stop=False
    while True:
        if pa==0 and pb==0:                      # free time: no forced division pending
            k=mb-ma
            if aperto is not None:
                k0,misto,ts=aperto; d=k-k0
                if misto:
                    dl[d]+=1; dur.append(t-ts)
                    if seq: dl_prev[seq[-1]][d]+=1
                    seq.append(d); fine_ultima=t
                else:
                    same_n+=1; same_nonzero+= (d!=0)
            if fuso or t>=TMAX: break
            misto=par(a)!=par(b)
            if misto and fine_ultima is not None: attese[classe(k)].append(t-fine_ultima)
            if misto and fine_ultima is None: fine_ultima=t
            aperto=(k,misto,t)
            if k==0:
                c=(b[0]-a[0],b[1]-a[1]); n_lib0.append(math.hypot(float(c[0]),float(c[1])))
        # bound on the normalized gap
        k=mb-ma
        if k>=0: f=3**k; c=(b[0]-f*a[0],b[1]-f*a[1]); Pl,Ph=Px,Py
        else: f=3**(-k); c=(a[0]-f*b[0],a[1]-f*b[1]); Pl,Ph=Py,Px
        n=math.hypot(float(c[0]),float(c[1]))/float(f)
        lim=math.exp(min(ma,mb)*LN3-0.5*t*LN2)+Pl+Ph/float(f)
        nstep+=1
        if n>lim*(1+1e-9)+1e-12: viol+=1
        if lim>0: maxratio=max(maxratio,n/lim)
        if t%7==0: Pvals.append(Px); nvals.append(n)
        a,oa=vstep(a); b,ob=vstep(b); ma+=oa; mb+=ob
        pa=2 if oa else max(pa-1,0); pb=2 if ob else max(pb-1,0)
        Px=(3*Px+1)/R2 if oa else Px/R2; Py=(3*Py+1)/R2 if ob else Py/R2
        t+=1
        if not fuso and a==b and ma==mb: fuso=True; assorbite+=1
    seqs.append(seq)
print(f"pairs {NP} with {BITS} bits, up to {TMAX} steps: merged {assorbite} | steps followed {nstep} | time {time.time()-t0:.1f} s")
N=sum(dl.values())
print(f"1. Free times with odd gap (active): {N}. Level jump until the next free time:")
for d in (-1,0,1):
    p=dl[d]/N; se=1.96*math.sqrt(p*(1-p)/N); print(f"     jump {d:+d}: {100*p:.2f}% ± {100*se:.2f}   (expected {25 if d else 50}%)")
print("   other values of the jump:",{d:v for d,v in dl.items() if d not in (-1,0,1)})
print(f"   free times with even gap: {same_n}, of which with jump different from 0: {same_nonzero}")
print("   jump given the previous active jump (independence):")
for pv in (-1,0,1):
    tot=sum(dl_prev[pv].values()); print(f"     previous {pv:+d} ({tot} cases): "+", ".join(f"{d:+d}: {100*dl_prev[pv][d]/tot:.1f}%" for d in (-1,0,1)))
def corr(lag):
    xs=[];ys=[]
    for s in seqs:
        for i in range(len(s)-lag): xs.append(s[i]); ys.append(s[i+lag])
    n=len(xs); mx=sum(xs)/n; my=sum(ys)/n
    return sum((x-mx)*(y-my) for x,y in zip(xs,ys))/math.sqrt(sum((x-mx)**2 for x in xs)*sum((y-my)**2 for y in ys)),n
for lag in (1,2,3):
    r,n=corr(lag); print(f"     correlation between active jumps at distance {lag}: {r:+.4f}  (n = {n}, 95% threshold: {1.96/math.sqrt(n):.4f})")
dur.sort(); print(f"   duration of an active excursion, in steps: mean {sum(dur)/len(dur):.2f}, 99%: {dur[int(.99*len(dur))]}, largest {dur[-1]}")
print(f"2. Bound on the normalized gap: violations {viol} out of {nstep} steps | largest ratio gap/bound {maxratio:.4f}")
Pvals.sort(); nvals.sort(); n_lib0.sort()
q=lambda v,p: v[min(len(v)-1,int(p*len(v)))]
print(f"   series P of a single orbit: mean {sum(Pvals)/len(Pvals):.3f}, 99%: {q(Pvals,.99):.2f}, 99,9%: {q(Pvals,.999):.2f}, largest {Pvals[-1]:.2f}")
print(f"   normalized gap: mean {sum(nvals)/len(nvals):.3f}, 99%: {q(nvals,.99):.2f}, largest {nvals[-1]:.2f}")
print(f"   gap at the free times of level 0 ({len(n_lib0)} times): median {q(n_lib0,.5):.2f}, 90%: {q(n_lib0,.9):.2f}, 99%: {q(n_lib0,.99):.2f}, largest {n_lib0[-1]:.1f}")
print("3. Wait between the end of an active excursion and the next active time, in steps:")
for kk in sorted(attese):
    v=sorted(attese[kk]); print(f"     {kk:38s}: cases {len(v):6d}, mean {sum(v)/len(v):5.2f}, 99%: {q(v,.99):3d}, largest {v[-1]}")
print("total time",round(time.time()-t0,1),"s")

# ── cell 8 · run_k6t1vc7bfhrdhb9jhcten3x9em · succeeded ─────────────────────────────────────────────

import random, math, time
from collections import Counter, defaultdict
t0=time.time()
def par(z): return (z[0]+z[1])&1
def divpi(z): return ((z[0]+z[1])>>1,(z[1]-z[0])>>1)
def unit(z):
    a,b=z; s=1 if (a+b)&3==1 else -1
    return (s,0) if a&1 else (0,s)
def vstep(z):
    if par(z):
        u=unit(z); return divpi((3*z[0]+u[0],3*z[1]+u[1])),1
    return divpi(z),0
rnd=random.Random(777001)
BITS=512; TMAX=900
for nome,dist,NP in (("d = 1",(1,0),14000),("d = 5 + 2i",(5,2),5000)):
    dl=Counter(); same_n=same_nz=0; primo=Counter(); seqs=[]
    for _ in range(NP):
        z=(rnd.getrandbits(BITS)-2**(BITS-1),rnd.getrandbits(BITS)-2**(BITS-1)); a=z; b=(z[0]+dist[0],z[1]+dist[1]); ma=mb=pa=pb=0; t=0
        aperto=None; fuso=False; seq=[]
        while True:
            if pa==0 and pb==0:
                k=mb-ma
                if aperto is not None:
                    k0,misto=aperto
                    if misto: dl[k-k0]+=1; seq.append(k-k0)
                    else: same_n+=1; same_nz+=(k!=k0)
                if fuso or t>=TMAX: break
                aperto=(k,par(a)!=par(b))
            a,oa=vstep(a); b,ob=vstep(b); ma+=oa; mb+=ob
            pa=2 if oa else max(pa-1,0); pb=2 if ob else max(pb-1,0); t+=1
            if not fuso and a==b and ma==mb: fuso=True
        seqs.append(seq)
    N=sum(dl.values())
    print(f"{nome}: pairs {NP}, active times {N}, free times with even gap {same_n} (with nonzero jump: {same_nz})")
    for d in (-1,0,1):
        p=dl[d]/N; se=1.96*math.sqrt(p*(1-p)/N); print(f"     jump {d:+d}: {100*p:.2f}% ± {100*se:.2f}")
    xs=[];ys=[]
    for s in seqs:
        for i in range(len(s)-1): xs.append(s[i]); ys.append(s[i+1])
    n=len(xs); mx=sum(xs)/n; my=sum(ys)/n
    r=sum((x-mx)*(y-my) for x,y in zip(xs,ys))/math.sqrt(sum((x-mx)**2 for x in xs)*sum((y-my)**2 for y in ys))
    print(f"     correlation at distance 1: {r:+.4f} (95% threshold: {1.96/math.sqrt(n):.4f}) | other values: {[d for d in dl if d not in (-1,0,1)]}")
print("time",round(time.time()-t0,1),"s")

# ── A separate Python from here: the variables above aren't in it. This file is missing a cell that ran in this Python session. If you re-run the file, the cells below may give different results ──

# ── cell 9 · run_21zthk3scpsc9qrnee45xtq1zh · succeeded ─────────────────────────────────────────────
# Clock (piece 1, second part). Exact check of the rule by which
# w = pi-adic valuation of c at the common free times changes, and of the Lyapunov function.
import random, math
from collections import Counter, defaultdict
random.seed(20261230)

def par(a,b): return (a+b)&1            # 1 = odd (not divisible by pi)
def divpi(a,b): return ((a+b)>>1, (b-a)>>1)
def unit(a,b):
    s = 1 if (a+b)%4==1 else -1
    return (s,0) if a&1 else (0,s)
def vstep(a,b):
    if par(a,b):
        u=unit(a,b); a,b=3*a+u[0],3*b+u[1]
        return divpi(a,b)+(1,u)
    return divpi(a,b)+(0,None)
def val(a,b):
    if a==0 and b==0: return 10**9
    w=0
    while not par(a,b): a,b=divpi(a,b); w+=1
    return w
def mulpi_pow(a,b,n):
    for _ in range(n): a,b=a-b,a+b
    return a,b
def ak(k):
    if k==0: return 10**9
    if k&1: return 4
    v=0; kk=k
    while kk%2==0: kk//=2; v+=1
    return 4+2*v

def rand_odd_gauss(bits):
    while True:
        a=random.getrandbits(bits)-(1<<(bits-1)); b=random.getrandbits(bits)-(1<<(bits-1))
        if par(a,b): return a,b

# 1) Transitions. Common free time, c even (w>=1). Case (O,O): x odd, y=3^k x+c odd.
#    After 3 steps V: y' = 3^k x' + c', c' = (3c + u_y - 3^k u_x)/pi^3.
viol=0; tot=0
tab=defaultdict(Counter)       # (class of w with respect to a) -> Counter(w')
w1=Counter(); w2=Counter()
for k in list(range(0,13))+[16,24,32,48,64]:
    a=ak(k); p3=3**k
    for w in list(range(1,14))+[a-1,a,a+1,a+5] if a<10**8 else list(range(1,14)):
        if w<1: continue
        for rep in range(60):
            o=rand_odd_gauss(40); c=mulpi_pow(o[0],o[1],w)
            base=rand_odd_gauss(200)
            # the 4 units of x: x = base + pi*t with t in 4 classes mod pi^2 -> 4 odd classes mod pi^3
            seen={}
            for t in [(0,0),(1,0),(0,1),(1,1)]:
                d=mulpi_pow(t[0],t[1],1); x=(base[0]+d[0],base[1]+d[1])
                ux=unit(*x); seen[ux]=x
            assert len(seen)==4
            wps=[]
            for ux,x in seen.items():
                y=(p3*x[0]+c[0],p3*x[1]+c[1])
                assert par(*y)
                uy=unit(*y)
                xs=x; ys=y
                for _ in range(3):
                    r=vstep(*xs); xs=r[:2]
                    r=vstep(*ys); ys=r[:2]
                cp=(ys[0]-p3*xs[0], ys[1]-p3*xs[1])
                # formula
                D=(3*c[0]+uy[0]-p3*ux[0], 3*c[1]+uy[1]-p3*ux[1])
                Dd=D
                for _ in range(3):
                    assert not par(*Dd); Dd=divpi(*Dd)
                tot+=1
                if Dd!=cp: viol+=1
                wp=val(*cp); wps.append(wp)
                # prediction
                if w>=3:
                    s=(-1)**k
                    if uy!=(s*ux[0],s*ux[1]): viol+=1
                    if k==0:
                        if wp!=w-3: viol+=1
                    elif w<a:
                        if wp!=w-3: viol+=1
                    elif w>a:
                        if wp!=a-3: viol+=1
                elif w==2:
                    s=-(-1)**k
                    if uy!=(s*ux[0],s*ux[1]): viol+=1
            wps.sort()
            if w>=3 and k>0 and w==a:
                j=[v-(a-3) for v in wps]
                if not (j[0]==1 and j[1]==1 and j[2]==2 and j[3]>=3): viol+=1
                tab['w=a: j']+=Counter(min(v,6) for v in j)
            if w==2:
                if not (wps[0]==0 and wps[1]==0 and wps[2]==1 and wps[3]>=2): viol+=1
                w2[tuple(min(v,5) for v in wps)]+=1
            if w==1:
                w1[tuple(min(v,5) for v in wps)]+=1
print("cases (O,O) checked:", tot, " violations:", viol)
print("w=a, distribution of j over the 4 units (6 = 6 or more):", dict(sorted(tab['w=a: j'].items())))
print("w=2, values of w' over the 4 units (sorted, 5 = 5 or more):", dict(sorted(w2.items())))
print("w=1, values of w' over the 4 units (sorted, 5 = 5 or more):", dict(sorted(w1.items())))

# 2) c = 0 with k>=1: after (O,O) w' = a-3
v0=0; n0=0
for k in range(1,40):
    a=ak(k); p3=3**k
    for rep in range(20):
        x=rand_odd_gauss(200); y=(p3*x[0],p3*x[1]); xs=x; ys=y
        for _ in range(3):
            xs=vstep(*xs)[:2]; ys=vstep(*ys)[:2]
        cp=(ys[0]-p3*xs[0], ys[1]-p3*xs[1]); n0+=1
        if val(*cp)!=a-3: v0+=1
print("c=0, k from 1 to 39:", n0, "cases, violations of w'=a-3:", v0)

# 3) Lyapunov: weights and inequality per step
lam=0.95; r2=math.sqrt(2)
wf=1.0; wp1=1/(r2*lam); wp2=wp1/(r2*lam)
coef=0.5*wf/r2+0.5*wp2*3/r2; const=0.5*wp2/r2
print("weights: free 1, one pending %.4f, two pending %.4f"%(wp1,wp2))
print("free state: E[Phi'] = %.4f*P + %.4f  (required coefficient <= %.2f)"%(coef,const,lam))
print("two pending -> one: %.4f*P against lam*w2*P = %.4f*P"%(wp1/r2, lam*wp2))
print("one pending -> free: %.4f*P against lam*w1*P = %.4f*P"%(wf/r2, lam*wp1))

# ── cell 10 · run_myzgh716xeva5ehtcp7zwe1nqs · succeeded ────────────────────────────────────────────
# Piece 1, second part: (A) duration of the wait from states chosen on purpose (also the worst ones),
# (B) at the common free times of true pairs: |c| <= Phi at level 0, duration of the blocks,
#     values of Phi at the active times of level 0.
import random, math, statistics
from collections import defaultdict, Counter
random.seed(3012202601)
R2=math.sqrt(2); LAM=0.95; W1=1/(R2*LAM); W2=W1/(R2*LAM)

def par(a,b): return (a+b)&1
def divpi(a,b): return ((a+b)>>1, (b-a)>>1)
def unit(a,b):
    s = 1 if (a+b)%4==1 else -1
    return (s,0) if a&1 else (0,s)
def vstep(a,b):
    if par(a,b):
        u=unit(a,b); return divpi(3*a+u[0],3*b+u[1])+(1,)
    return divpi(a,b)+(0,)
def val(a,b,cap=10**6):
    if a==0 and b==0: return cap
    w=0
    while not par(a,b): a,b=divpi(a,b); w+=1
    return w
def mulpi_pow(a,b,n):
    for _ in range(n): a,b=a-b,a+b
    return a,b
def ak(k):
    k=abs(k)
    if k==0: return None
    if k&1: return 4
    v=0
    while k%2==0: k//=2; v+=1
    return 4+2*v
def rnd(bits): return random.getrandbits(bits)-(1<<(bits-1))
def rand_odd(bits):
    while True:
        a,b=rnd(bits),rnd(bits)
        if par(a,b): return a,b

# ---------- (A) wait T (in free steps) from a state (k, c) with fixed w ----------
def attesa(k,c,bits=700,maxfree=5000):
    x=(rnd(bits),rnd(bits)); p3=3**k
    y=(p3*x[0]+c[0],p3*x[1]+c[1]); T=0
    while T<maxfree:
        cc=(y[0]-p3*x[0],y[1]-p3*x[1])
        if cc==(0,0) and k==0: return T,'merging'
        if par(*cc): return T,'attivo'
        if par(*x):
            for _ in range(3):
                x=vstep(*x)[:2]; y=vstep(*y)[:2]
        else:
            x=divpi(*x); y=divpi(*y)
        T+=1
    return T,'limite'
print("(A) wait in free steps from chosen states: mean, maximum, theoretical bound 4(a+4)")
for k in [1,2,3,4,8,16,64,256,1024]:
    a=ak(k)
    for w in [1,2,3,a-1,a,a+1,a+20,200,None]:
        Ts=[]; fine=Counter()
        for rep in range(300):
            if w is None: c=(0,0)
            else:
                o=rand_odd(30); c=mulpi_pow(o[0],o[1],w)
            T,how=attesa(k,c); Ts.append(T); fine[how]+=1
        print("k=%4d a=%2d w=%4s  mean %.2f  max %3d  bound %3d  outcomes %s"%(k,a,'inf' if w is None else w,statistics.mean(Ts),max(Ts),4*(a+4),dict(fine)))
print("level 0: wait against w")
for w in [1,2,3,10,40,160]:
    Ts=[]; fine=Counter()
    for rep in range(300):
        o=rand_odd(30); c=mulpi_pow(o[0],o[1],w)
        T,how=attesa(0,c); Ts.append(T); fine[how]+=1
    print("k=0 w=%3d  mean %.2f  max %3d  outcomes %s"%(w,statistics.mean(Ts),max(Ts),dict(fine)))

# ---------- (B) true pairs z, z+d ----------
def simula(d,npairs,bits,maxsteps):
    out=dict(viol=0,nfree0=0,blocchi=defaultdict(list),phi0=[],phi_att=[],fuse=0,
             rit=[],salti=Counter(),maxrap=0.0)
    for _ in range(npairs):
        x=(rnd(bits),rnd(bits)); y=(x[0]+d[0],x[1]+d[1])
        pa=pb=0; ma=mb=0; Px=Py=math.hypot(*d); t=0; last=None; buoni=0; lastlev=None
        while t<maxsteps:
            if x==y and ma==mb: out['fuse']+=1; break
            if pa==0 and pb==0:
                k=mb-ma
                if k>=0: p3=3**k; c=(y[0]-p3*x[0],y[1]-p3*x[1])
                else: p3=3**(-k); c=(x[0]-p3*y[0],x[1]-p3*y[1])
                phi=Px+Py
                if k==0:
                    out['nfree0']+=1; n=math.hypot(*c)
                    if n>phi+1e-6: out['viol']+=1
                    if phi>0: out['maxrap']=max(out['maxrap'],n/phi)
                if par(*c):
                    if last is not None:
                        out['blocchi'][lastlev].append(t-last)
                    last=t; lastlev=('0' if k==0 else 'a=%d'%min(ak(k),10))
                    out['phi_att'].append(phi)
                    if k==0:
                        out['phi0'].append(phi)
                        if phi<=8: buoni+=1
            ox=par(*x); oy=par(*y)
            x=vstep(*x)[:2]; y=vstep(*y)[:2]
            if ox: ma+=1; Px=(3*Px+1)/R2; pa=2
            else: Px=Px/R2; pa=max(pa-1,0)
            if oy: mb+=1; Py=(3*Py+1)/R2; pb=2
            else: Py=Py/R2; pb=max(pb-1,0)
            t+=1
        out['rit'].append(buoni)
    return out
def q(v,p): 
    v=sorted(v); return v[min(len(v)-1,int(p*len(v)))]
for d in [(1,0),(5,2)]:
    o=simula(d,1500,512,900)
    print("\n(B) d =",d," pairs 1500, merged within 900 steps:",o['fuse'])
    print("common free times of level 0:",o['nfree0']," violations of |c| <= Px+Py:",o['viol']," largest ratio |c|/(Px+Py): %.3f"%o['maxrap'])
    for lev in sorted(o['blocchi']):
        v=o['blocchi'][lev]
        print("  block from active time to active time, starting level %-5s: n=%6d mean %.2f  99%% %d  max %d"%(lev,len(v),statistics.mean(v),q(v,0.99),max(v)))
    v=o['phi_att']; print("  Phi at the active times: n=%d mean %.2f  median %.2f  99%% %.2f  max %.2f"%(len(v),statistics.mean(v),q(v,0.5),q(v,0.99),max(v)))
    v=o['phi0'];    print("  Phi at the active times of level 0: n=%d mean %.2f  median %.2f  99%% %.2f  max %.2f"%(len(v),statistics.mean(v),q(v,0.5),q(v,0.99),max(v)))
    print("  proportion of the active times of level 0 with Phi <= 8: %.1f%%"%(100*sum(1 for z in v if z<=8)/len(v)))

# ── cell 11 · run_gt5jr12wbq53xdf01j3c8s8e8b · succeeded ────────────────────────────────────────────
import os, math, random, time
import numpy as np

SQ2 = math.sqrt(2.0)
LAM = 0.95
WGT = [1.0, 1.0/(SQ2*LAM), 1.0/(2*LAM*LAM)]   # weights: free, one pending division, two
UNITS = [(1,0),(-1,0),(0,1),(0,-1)]

def unit(a, b):
    # the only unit u with 3z+u divisible by pi^3 = -2+2i
    for ua, ub in UNITS:
        A = 3*a+ua; B = 3*b+ub
        if (A+B) % 4 == 0 and (B-A) % 4 == 0:
            return ua, ub
    raise ValueError("no unit")

def simula(d, npairs, bits, maxsteps, seed):
    rng = random.Random(seed)
    absd = math.hypot(d[0], d[1])
    out = []
    for p in range(npairs):
        xa = rng.getrandbits(bits); xb = rng.getrandbits(bits)
        ya = xa + d[0]; yb = xb + d[1]
        xp = yp = 0; xm = ym = 0; Px = Py = absd
        fused = -1
        T = []; S = []; U = []
        for t in range(maxsteps):
            if xp == yp and xm == ym and xa == ya and xb == yb:
                fused = t; break
            if xp == 0 and yp == 0:
                ex = ((xa+xb) & 1) == 0; ey = ((ya+yb) & 1) == 0
                if ex != ey:
                    T.append(t); S.append(ym-xm); U.append(Px+Py)
            # step of the orbit x
            if xp > 0:
                xa, xb = (xa+xb) >> 1, (xb-xa) >> 1; xp -= 1; Px /= SQ2
            elif ((xa+xb) & 1) == 0:
                xa, xb = (xa+xb) >> 1, (xb-xa) >> 1; Px /= SQ2
            else:
                ua, ub = unit(xa, xb); A = 3*xa+ua; B = 3*xb+ub
                xa, xb = (A+B) >> 1, (B-A) >> 1; xp = 2; xm += 1; Px = (3*Px+1)/SQ2
            if yp > 0:
                ya, yb = (ya+yb) >> 1, (yb-ya) >> 1; yp -= 1; Py /= SQ2
            elif ((ya+yb) & 1) == 0:
                ya, yb = (ya+yb) >> 1, (yb-ya) >> 1; Py /= SQ2
            else:
                ua, ub = unit(ya, yb); A = 3*ya+ua; B = 3*yb+ub
                ya, yb = (A+B) >> 1, (B-A) >> 1; yp = 2; ym += 1; Py = (3*Py+1)/SQ2
        out.append((fused, np.array(T), np.array(S), np.array(U)))
    return out

# NB: here U is Px+Py at the active times (both free), so it coincides with Phi (weight 1).
MAXS = 4000; BITS = 2100; NP = 300
casi = [((1,0), 11), ((1000,777), 12), ((10**6,3), 13)]
cache = os.path.join(os.environ.get("CS_WORKDIR", "."), ".cache"); os.makedirs(cache, exist_ok=True)
RES = {}
t0 = time.time()
for d, seed in casi:
    r = simula(d, NP, BITS, MAXS, seed)
    RES[d] = r
    try:
        np.savez_compressed(os.path.join(cache, f"t10_prove_d{d[0]}_{d[1]}.npz"),
                            fused=np.array([x[0] for x in r]),
                            T=np.array([x[1] for x in r], dtype=object),
                            S=np.array([x[2] for x in r], dtype=object),
                            U=np.array([x[3] for x in r], dtype=object), allow_pickle=True)
    except Exception as e:
        print("saving failed:", type(e).__name__)
    print(f"d={d}: simulated in {time.time()-t0:.0f} s from the start")

for d, seed in casi:
    r = RES[d]; absd = math.hypot(*d)
    fused = np.array([x[0] for x in r])
    print(f"\n===== d = {d[0]}+{d[1]}i, |d| = {absd:.1f}, {NP} pairs, {MAXS} steps =====")
    # (E) proportion of pairs merged within t steps
    for tt in (250, 500, 1000, 2000, 4000):
        print(f"  merged within {tt:5d} steps: {np.mean((fused >= 0) & (fused <= tt))*100:5.1f} %")
    # (A) descent of U after n active times
    print("  U at the n-th active time (pairs not merged yet):")
    for n in (1, 2, 5, 10, 20, 50, 100, 200, 300):
        v = np.array([x[3][n-1] for x in r if len(x[3]) >= n])
        if len(v) >= 20:
            print(f"    n={n:4d}: pairs {len(v):3d}, mean {v.mean():12.2f}, median {np.median(v):10.2f}, max {v.max():12.2f}")
    # (B) one attempt from the first active time (t=0, level 0, U=2|d|)
    u0 = 2*absd; h = math.ceil(math.log(2+u0)/math.log(1/LAM))
    ok = fus = cens = tot = 0; liv0 = 0; Uh = []
    for f, T, S, U in r:
        if len(S) == 0 or S[0] != 0 or T[0] != 0:
            continue
        tot += 1
        if len(S) > h:
            Uh.append(U[h])
            if S[h] == 0:
                liv0 += 1
                if U[h] <= 8: ok += 1
        elif f >= 0: fus += 1
        else: cens += 1
    Uh = np.array(Uh)
    print(f"  attempt from time 0: u = {u0:.1f}, h = {h}, bound 1/(4*sqrt(h)) = {1/(4*math.sqrt(h)):.4f}, C(2h,h)/4^h = {math.comb(2*h,h)/4**h:.4f}")
    print(f"    pairs started from an active time at level 0: {tot}; merged before h active steps: {fus}; out of time: {cens}")
    print(f"    level 0 after h active steps: {liv0} ({liv0/max(tot,1):.4f}); level 0 and U<=8: {ok} ({ok/max(tot,1):.4f})")
    if len(Uh): print(f"    U after h active steps: mean {Uh.mean():.2f}, 99% {np.percentile(Uh,99):.2f}, max {Uh.max():.2f}")
    # (C) mean duration per active step
    dur = [ (T[-1]-T[0])/(len(T)-1) for f, T, S, U in r if len(T) >= 50 ]
    if dur: print(f"  division steps per active step (pairs with at least 50 active times): mean {np.mean(dur):.2f}, max {np.max(dur):.2f}")
    # (D) occasions: active time, level 0, U <= 8; merging within 60 steps of the occasion
    nocc = 0; seguite = 0; occ_per_nonfuse = []
    for f, T, S, U in r:
        m = (S == 0) & (U <= 8)
        tocc = T[m]
        if f < 0: occ_per_nonfuse.append(len(tocc)); tocc = tocc[tocc <= MAXS-60]
        nocc += len(tocc)
        if f >= 0: seguite += int(np.sum(f - tocc <= 60))
    print(f"  occasions (active, level 0, U<=8): {nocc}; followed by merging within 60 steps: {seguite} ({seguite/max(nocc,1)*100:.1f} %)")
    if occ_per_nonfuse:
        print(f"  unmerged pairs: {len(occ_per_nonfuse)}; occasions they had: min {min(occ_per_nonfuse)}, median {np.median(occ_per_nonfuse):.0f}, max {max(occ_per_nonfuse)}")
    # (F) all the starts (level 0, U<=3) with h=32
    h2 = math.ceil(math.log(2+3)/math.log(1/LAM)); a = b = c2 = 0
    for f, T, S, U in r:
        idx = np.where((S == 0) & (U <= 3))[0]
        for i in idx:
            if i + h2 < len(S):
                a += 1
                if S[i+h2] == 0 and U[i+h2] <= 8: b += 1
            elif f >= 0:
                a += 1; c2 += 1
    if a: print(f"  starts with level 0 and U<=3 (h={h2}): {a}; after h active steps level 0 and U<=8: {b} ({b/a:.4f}); already merged: {c2} ({c2/a:.4f}); bound {1/(4*math.sqrt(h2)):.4f}")
print(f"\ntotal time {time.time()-t0:.0f} s")

# ── cell 12 · run_3r63cpnsjtpmqrxxqpxf7aj5fg · succeeded ────────────────────────────────────────────
import numpy as np, math, time
from fractions import Fraction

# EXACT check (not by sampling) of the probability facts used by Theorems 8 and 10.
# All the 2^N classes modulo pi^N are enumerated and, for each history (first t digits), the classes are counted.
N = 20            # digits
TEND = N - 2      # last time (in divisions) whose state is decided by the class
UNITS = [(1,0),(-1,0),(0,1),(0,-1)]

def unit_vec(a, b):
    ua = np.zeros_like(a); ub = np.zeros_like(a); code = np.full(a.shape, -1, np.int8)
    for j, (p, q) in enumerate(UNITS):
        A = 3*a+p; B = 3*b+q
        ok = ((A+B) % 4 == 0) & ((B-A) % 4 == 0)
        ua[ok] = p; ub[ok] = q; code[ok] = j
    return ua, ub, code

def valpi(ca, cb, cap=62):
    w = np.zeros(ca.shape, np.int8); a = ca.copy(); b = cb.copy()
    zero = (a == 0) & (b == 0); alive = ~zero
    for _ in range(cap):
        ev = alive & (((a+b) & 1) == 0)
        if not ev.any(): break
        na = (a+b) >> 1; nb = (b-a) >> 1
        a = np.where(ev, na, a); b = np.where(ev, nb, b); w += ev; alive = ev
    w[zero] = 99
    return w

def a_di_k(k):
    k = abs(k)
    if k == 0: return 99
    n = 3**k - (-1)**k; v = 0
    while n % 2 == 0: n //= 2; v += 1
    return 2*v
ATAB = np.array([a_di_k(k) for k in range(0, 40)], dtype=np.int8)

def salto_atteso(R):
    # Chain of the excursion (Theorem 8). At the active time t the point X is odd and Y even.
    # D = multiplications(X) - multiplications(Y). Returns P(next common free time <= t+R, with D = j).
    st = {(2, 0, 1): Fraction(1)}; fine = {}
    for s in range(1, R):
        nuovo = {}
        for (px, py, D), pr in st.items():
            xs = [(px-1, D, Fraction(1))] if px > 0 else [(0, D, Fraction(1, 2)), (2, D+1, Fraction(1, 2))]
            for nx, D1, p1 in xs:
                ys = [(py-1, D1, Fraction(1))] if py > 0 else [(0, D1, Fraction(1, 2)), (2, D1-1, Fraction(1, 2))]
                for ny, D2, p2 in ys:
                    key = (nx, ny, D2); p = pr*p1*p2
                    if nx == 0 and ny == 0: fine[D2] = fine.get(D2, 0) + p
                    else: nuovo[key] = nuovo.get(key, 0) + p
        st = nuovo
    return fine

H = 1 << (N//2)
A0, B0 = np.meshgrid(np.arange(H, dtype=np.int64), np.arange(H, dtype=np.int64), indexing='ij')
za = A0.ravel(); zb = B0.ravel()
a = za.copy(); b = zb.copy(); I = np.zeros(a.size, np.int64)
for i in range(N):
    dg = (a+b) & 1; I |= dg << i; a = a - dg; a, b = (a+b) >> 1, (b-a) >> 1
order = np.argsort(I); assert (I[order] == np.arange(1 << N)).all()
za = za[order]; zb = zb[order]
print(f"classes modulo pi^{N}: {za.size}, all distinct in the first {N} digits")

def gruppi(arr, t): return arr.reshape(-1, 1 << t)     # column = history (first t digits)
def costante(arr, t):
    M = gruppi(arr, t); return M.max(0) == M.min(0)

TOT = {}
def controlla(d):
    t0 = time.time()
    xa, xb = za.copy(), zb.copy(); ya, yb = za + d[0], zb + d[1]
    xp = np.zeros(za.size, np.int8); yp = xp.copy(); xm = xp.copy(); ym = xp.copy()
    CF = []; K = []; W = []; EX = []; EY = []
    n1 = n2 = n3 = n4 = 0; bad = {"stato": 0, "moneta": 0, "unita": 0, "scarto": 0}
    for t in range(TEND+1):
        R = 1 << (N-t)
        for arr in (xp, yp, xm, ym):                      # C1
            bad["stato"] += int((~costante(arr, t)).sum())
        n1 += 1 << t
        ex = ((xa+xb) & 1) == 0; ey = ((ya+yb) & 1) == 0
        for pend, ev in ((xp, ex), (yp, ey)):             # C2
            lib = gruppi(pend, t)[0] == 0
            somma = gruppi(ev.astype(np.int64), t).sum(0)
            bad["moneta"] += int((somma[lib] != R//2).sum()); n2 += int(lib.sum())
        uxa, uxb, ucx = unit_vec(xa, xb); uya, uyb, ucy = unit_vec(ya, yb)
        if t <= N-3:                                      # C3
            for pend, uc in ((xp, ucx), (yp, ucy)):
                lib = gruppi(pend, t)[0] == 0
                for j in range(4):
                    cnt = gruppi((uc == j).astype(np.int64), t).sum(0)
                    bad["unita"] += int((cnt[lib] != R//8).sum())
                n3 += int(lib.sum())
        cf = (xp == 0) & (yp == 0); k = (ym.astype(np.int64) - xm.astype(np.int64))
        p3 = 3 ** np.abs(k)
        ca = np.where(k >= 0, ya - p3*xa, xa - p3*ya); cb = np.where(k >= 0, yb - p3*xb, xb - p3*yb)
        cfg = gruppi(cf, t)[0]                            # C4
        bad["scarto"] += int((~costante(ca, t))[cfg].sum()) + int((~costante(cb, t))[cfg].sum()); n4 += int(cfg.sum())
        w = valpi(ca, cb)
        CF.append(cf.copy()); K.append(k.astype(np.int8)); W.append(w); EX.append(ex.copy()); EY.append(ey.copy())
        for which in (0, 1):
            if which == 0: a_, b_, p_, m_, ua, ub, e_ = xa, xb, xp, xm, uxa, uxb, ex
            else:          a_, b_, p_, m_, ua, ub, e_ = ya, yb, yp, ym, uya, uyb, ey
            dom = (p_ == 0) & (~e_)
            A = np.where(dom, 3*a_+ua, a_); B = np.where(dom, 3*b_+ub, b_)
            assert (((A+B) & 1) == 0).all()
            na = (A+B) >> 1; nb = (B-A) >> 1
            np_ = np.where(dom, 2, np.maximum(p_-1, 0)).astype(np.int8); nm = (m_ + dom).astype(np.int8)
            if which == 0: xa, xb, xp, xm = na, nb, np_, nm
            else:          ya, yb, yp, ym = na, nb, np_, nm
    print(f"  C1 state decided by the first t digits: {n1} histories, violations {bad['stato']}")
    print(f"  C2 fair coin of the free point: {n2} cases (history, point), violations {bad['moneta']}")
    print(f"  C3 units equally likely (1/8 each): {n3} cases, violations {bad['unita']}")
    print(f"  C4 level and gap decided by the history at the common free times: {n4} histories, violations {bad['scarto']}")
    # C5: jump of the level after an active time; EXACT counts by history against the chain of Theorem 8
    nk = np.zeros(za.size, np.int64); valido = np.zeros(za.size, bool)
    n5 = 0; bad5 = 0; esempi = {}
    for t in range(TEND, -1, -1):
        cf = CF[t]; k = K[t].astype(np.int64); att = cf & (EX[t] != EY[t])
        if t < TEND:
            R = 1 << (N-t); Rst = TEND - t
            ag = gruppi(att, t); assert (ag.max(0) == ag.min(0)).all()
            sel = ag[0]
            if sel.any():
                J = np.where(valido, nk - k, 9)
                fine = salto_atteso(Rst)
                err = np.zeros(int(sel.sum()), bool); attesi = []
                for j in (-1, 0, 1):
                    e = Fraction(R) * (Fraction(1, 2)*fine.get(j, 0) + Fraction(1, 2)*fine.get(-j, 0)); assert e.denominator == 1
                    attesi.append(int(e))
                    err |= gruppi((att & (J == j)).astype(np.int64), t).sum(0)[sel] != int(e)
                err |= gruppi((att & (J != 9) & (np.abs(J) > 1)).astype(np.int64), t).sum(0)[sel] != 0
                bad5 += int(err.sum()); n5 += int(sel.sum()); esempi[t] = (int(sel.sum()), R, attesi)
        nk = np.where(cf, k, nk); valido = valido | cf
    print(f"  C5 jump of the level: {n5} active histories, histories with counts different from the exact chain: {bad5}")
    for t in sorted(esempi)[:1] + [x for x in sorted(esempi) if x == 10]:
        s, R, at = esempi[t]
        print(f"     time {t}: {s} active histories, {R} classes per history; jumps -1, 0, +1 decided within time {TEND}: {at}")
    # C6: table of the clock with its probabilities
    n6 = 0; bad6 = 0; el = 0; badel = 0
    for t in range(0, TEND-2):
        R = 1 << (N-t)
        cf = CF[t]; k = K[t].astype(np.int64); w = W[t].astype(np.int64)
        oo = cf & (~EX[t]) & (~EY[t]) & (w >= 1); ee = cf & EX[t] & EY[t] & (w >= 1)
        assert (cf & (w >= 1) & (EX[t] != EY[t])).sum() == 0
        w1 = W[t+1].astype(np.int64)
        badel += int((ee & ~CF[t+1]).sum()) + int((ee & (w < 99) & (w1 != w-1)).sum()) + int((ee & (w == 99) & (w1 != 99)).sum()); el += int(ee.sum())
        w3 = W[t+3].astype(np.int64); a = ATAB[np.abs(k)].astype(np.int64)
        badel += int((oo & ~CF[t+3]).sum()) + int((oo & (K[t+3] != K[t])).sum())
        m1 = oo & (w >= 3) & (w < a); badel += int((m1 & (w3 != w-3)).sum())
        m2 = oo & (w > a);            badel += int((m2 & (w3 != a-3)).sum())
        el += int(oo.sum())
        tipo_w = gruppi(w, t)[0]; tipo_a = gruppi(a, t)[0]; tipo_cf = gruppi(cf, t)[0]
        def conta(mask): return gruppi(mask.astype(np.int64), t).sum(0)
        g = tipo_cf & (tipo_w == tipo_a) & (tipo_a < 99)
        if g.any():
            bad6 += int((conta(oo & (w3 == a-2))[g] != R//4).sum()) + int((conta(oo & (w3 == a-1))[g] != R//8).sum()) + int((conta(oo & (w3 >= a))[g] != R//8).sum()); n6 += int(g.sum())
        g = tipo_cf & (tipo_w == 2)
        if g.any():
            bad6 += int((conta(oo & (w3 == 0))[g] != R//4).sum()) + int((conta(oo & (w3 == 1))[g] != R//8).sum()) + int((conta(oo & (w3 >= 2))[g] != R//8).sum()); n6 += int(g.sum())
        g = tipo_cf & (tipo_w == 1)
        if g.any():
            bad6 += int((conta(oo & (w3 == 0))[g] != R//4).sum()) + int((conta(oo & (w3 >= 1))[g] != R//4).sum()); n6 += int(g.sum())
    print(f"  C6 clock: {el} single transitions checked, violations {badel}; {n6} histories with w = a, 2 or 1, proportions different from the predicted ones: {bad6}")
    for key, val in (("C1", n1), ("C2", n2), ("C3", n3), ("C4", n4), ("C5", n5), ("C6passaggi", el), ("C6storie", n6),
                     ("violazioni", bad['stato']+bad['moneta']+bad['unita']+bad['scarto']+bad5+badel+bad6)):
        TOT[key] = TOT.get(key, 0) + val
    print(f"  time {time.time()-t0:.0f} s")

for d in [(1, 0), (5, 2), (1, 1), (1000, 777)]:
    print(f"\n===== d = {d[0]}+{d[1]}i =====")
    controlla(d)
print("\nTOTALS over the four distances:", TOT)

# ── A separate Python from here: the variables above aren't in it ──
__variables__(keep=0, names="A K N None R _ a attesa b bad base c classe con d dist e f fus i idx j k lim m mx my n nr odd out p par passo per q r r0 r2 range rep ris s se seen seguite t t0 tab tot v vstep w x z", back=0)

# ── cell 13 · run_ts1ep6dg574eftkmbtvm6hrv00 · succeeded ────────────────────────────────────────────
import numpy as np, time, os, json

# The map T on Z[i]: T(z) = z/pi if pi | z, otherwise 3z + u(z), pi = 1+i.
# Class mod pi^K = digits b_0..b_{K-1} (z = sum b_j pi^j). The rest of z is unknown: z = r + pi^K t.
# After e divisions K - e known digits are left. The parity asks for >= 1 known digit, the unit u asks for >= 3.
# Definition of the paper (f_K): the pair (z, z+d) merges, same step and same divisions,
# without ever needing an unknown digit.

PW = [(1, 0)]
for _ in range(40):
    a, b = PW[-1]
    PW.append((a - b, a + b))

def step(r, i, e):
    par = (r + i) & 1
    s = np.where(((r + i) % 4) == 1, 1, -1)
    rodd = (r & 1) == 1
    ur = np.where(rodd, s, 0); ui = np.where(rodd, 0, s)
    nr = np.where(par == 0, (r + i) >> 1, 3 * r + ur)
    ni = np.where(par == 0, (i - r) >> 1, 3 * i + ui)
    ne = e + (par == 0)
    return nr, ni, ne

def fused_level(K, d, chunk_bits=20):
    dr, di = d
    N = 1 << K
    out = np.zeros(N, dtype=bool)
    csize = 1 << min(K, chunk_bits)
    for start in range(0, N, csize):
        idx = np.arange(start, start + csize, dtype=np.int64)
        xr = np.zeros(csize, dtype=np.int64); xi = np.zeros(csize, dtype=np.int64)
        for j in range(K):
            bit = (idx >> j) & 1
            xr += bit * PW[j][0]; xi += bit * PW[j][1]
        yr = xr + dr; yi = xi + di
        ex = np.zeros(csize, dtype=np.int64); ey = ex.copy()
        act = idx.copy()
        while act.size:
            px = (xr + xi) & 1; py = (yr + yi) & 1
            remx = K - ex; remy = K - ey
            stall = (remx < 1) | ((px == 1) & (remx < 3)) | (remy < 1) | ((py == 1) & (remy < 3))
            keep = ~stall
            if not keep.all():
                xr, xi, ex, yr, yi, ey, act = (v[keep] for v in (xr, xi, ex, yr, yi, ey, act))
                if not act.size: break
            xr, xi, ex = step(xr, xi, ex)
            yr, yi, ey = step(yr, yi, ey)
            f = (xr == yr) & (xi == yi) & (ex == ey)
            if f.any():
                out[act[f]] = True
                keep = ~f
                xr, xi, ex, yr, yi, ey, act = (v[keep] for v in (xr, xi, ex, yr, yi, ey, act))
    return out

t0 = time.time()
F = {}
for K in range(12, 25):
    F[K] = fused_level(K, (1, 0))
    print(f"d=1  K={K:2d}  merged classes (definition of the paper) = {int(F[K].sum()):9d} of {1<<K:9d}  = {100*F[K].mean():.4f} %   [{time.time()-t0:.0f} s]", flush=True)
g = fused_level(20, (1, 1))
print(f"d=1+i K=20  merged = {int(g.sum())} of {1<<20} = {100*g.mean():.4f} %")

# Lean definition at level k: there is an n that works for ALL the z of the class.
# Equivalent to: for some j, all the 2^j subclasses at level k+j are merged in the sense of the paper.
print()
res = {}
for k in (12, 16, 20):
    row = []
    for j in range(0, 24 - k + 1):
        A = F[k + j].reshape(1 << j, 1 << k).all(axis=0)
        row.append(int(A.sum()))
    res[k] = row
    print(f"k={k}: classes mod pi^{k} with all the subclasses merged at level k+j, j=0..{24-k}:")
    print("   ", row)
    print(f"    j=0 (paper): {100*row[0]/(1<<k):.4f} %   maximum found (lower bound for Lean): {100*row[-1]/(1<<k):.4f} %")

os.makedirs(os.path.join(os.environ.get("CS_WORKDIR", "."), ".cache"), exist_ok=True)
with open(os.path.join(os.environ.get("CS_WORKDIR", "."), ".cache", "quote_due_definizioni.json"), "w") as fh:
    json.dump({"f_doc_d1": {str(K): int(F[K].sum()) for K in F}, "f20_d1pi": int(g.sum()), "lean_lower": {str(k): v for k, v in res.items()}}, fh)
print(f"total time {time.time()-t0:.0f} s")

# ── cell 14 · run_ck9790d792mny8k1ks5zc9dz2d · succeeded ────────────────────────────────────────────
import itertools, time, json, os

# Lean definition: the class r mod pi^k is merged if there is n with T^n(z) = T^n(z+d) and the same divisions
# for ALL z = r + pi^k x. A class merged in the sense of the paper is also merged in this sense.
# For the others I look for a witness: a concrete z of the class for which z and z+d never merge.
# "Never" is decided exactly: the pair (T^n z, T^n(z+d)) enters a cycle; if before the pair
# repeats the two values never coincide, they never will. If they coincide with different divisions,
# the difference of the divisions stays constant, so merging in the sense of Lean never happens.

def T1(r, i):
    if ((r + i) & 1) == 0:
        return (r + i) >> 1, (i - r) >> 1, 1
    s = 1 if ((r + i) % 4) == 1 else -1
    if r & 1:
        return 3 * r + s, 3 * i, 0
    return 3 * r, 3 * i + s, 0

def esito(z, d, cap=200000):
    """'fusa' (merged) / 'mai' (never) / 'coincide_div_diverse' (coincide, different divisions) / 'cap' for the concrete pair (z, z+d)."""
    xr, xi = z; yr, yi = z[0] + d[0], z[1] + d[1]
    ex = ey = 0
    seen = set()
    for n in range(cap):
        if (xr, xi) == (yr, yi):
            return 'fusa' if ex == ey else 'coincide_div_diverse'
        key = (xr, xi, yr, yi)
        if key in seen:
            return 'mai'
        seen.add(key)
        xr, xi, a = T1(xr, xi); ex += a
        yr, yi, b = T1(yr, yi); ey += b
    return 'cap'

def rep(idx, K):
    r = i = 0
    for j in range(K):
        if (idx >> j) & 1:
            r += PW[j][0]; i += PW[j][1]
    return r, i

XS = sorted(itertools.product(range(-3, 4), repeat=2), key=lambda t: (abs(t[0]) + abs(t[1]), t))
t0 = time.time()
out = {}
for k in (12, 16):
    pk = PW[k]
    nonfuse = [int(v) for v in (~F[k]).nonzero()[0]]
    senza = []; conta = {'mai': 0, 'coincide_div_diverse': 0}; tentativi_max = 0
    # cross-check: for the merged classes (paper) every z tried must merge
    fuse_idx = F[k].nonzero()[0]
    bad = 0
    for idx in fuse_idx[:: max(1, len(fuse_idx) // 2000)]:
        r0 = rep(int(idx), k)
        for (a, b) in XS[:9]:
            z = (r0[0] + pk[0] * a - pk[1] * b, r0[1] + pk[0] * b + pk[1] * a)
            if esito(z, (1, 0)) != 'fusa':
                bad += 1
    for idx in nonfuse:
        r0 = rep(idx, k)
        trovato = None
        for t, (a, b) in enumerate(XS):
            z = (r0[0] + pk[0] * a - pk[1] * b, r0[1] + pk[0] * b + pk[1] * a)
            e = esito(z, (1, 0))
            if e in ('mai', 'coincide_div_diverse'):
                trovato = e; tentativi_max = max(tentativi_max, t + 1); break
            if e == 'cap':
                print('cap reached', k, idx, (a, b))
        if trovato is None:
            senza.append(idx)
        else:
            conta[trovato] += 1
    out[k] = dict(classi=1 << k, fuse_documento=int(F[k].sum()), non_fuse=len(nonfuse), con_testimone=conta, senza_testimone=senza, tentativi_max=tentativi_max, controllo_fuse_fallito=bad)
    print(f"k={k}: classes {1<<k}, merged (paper) {int(F[k].sum())}, unmerged {len(nonfuse)}")
    print(f"    with a witness of non-merging: {conta}  (at most {tentativi_max} values of x tried per class)")
    print(f"    without a witness among the {len(XS)} values of x tried: {len(senza)}  {senza[:10]}")
    print(f"    cross-check on the merged classes: concrete unmerged pairs = {bad}")
    print(f"    so the classes merged in the sense of Lean: between {int(F[k].sum())} and {int(F[k].sum()) + len(senza)}   [{time.time()-t0:.0f} s]", flush=True)
with open(os.path.join(os.environ.get("CS_WORKDIR", "."), ".cache", "lean_def_esatto.json"), "w") as fh:
    json.dump({str(k): v for k, v in out.items()}, fh)

# ── cell 15 · run_2fc84m3sxsea472fmt43y6rn81 · succeeded ────────────────────────────────────────────
import numpy as np, time, math, json, os
from fractions import Fraction

# Division time: one step V = (3z+u if needed) then ONE division; after an odd step two pending divisions.
# Common free time: neither point has pending divisions. Active: in addition, different parities.
# Level = multiplications(y) - multiplications(x). Merging at time tau: same values and same multiplications.
# Facts to check on all the classes mod pi^K (K known digits, the rest unknown):
#  F1  every merging is preceded by at least one active time (J >= 1);
#  F2  two consecutive active times are at least 3 steps apart;
#  F3  if merging happens at time tau with J active times before it, then 3(J-1) < tau, that is J <= (tau+2)/3;
#  F4  merging happens at a time tau <= K.

PW = [(1, 0)]
for _ in range(40):
    a, b = PW[-1]; PW.append((a - b, a + b))

def vstep(r, i, p, m):
    """one step V on a point (vectorized): returns the new (r, i, pend, mult)."""
    free = p == 0
    par = (r + i) & 1
    odd = free & (par == 1)
    s = np.where(((r + i) % 4) == 1, 1, -1)
    rodd = (r & 1) == 1
    ur = np.where(rodd, s, 0); ui = np.where(rodd, 0, s)
    r2 = np.where(odd, 3 * r + ur, r); i2 = np.where(odd, 3 * i + ui, i)
    nr = (r2 + i2) >> 1; ni = (i2 - r2) >> 1
    np_ = np.where(odd, 2, np.maximum(p - 1, 0))
    return nr, ni, np_, m + odd

def controllo(K, d, chunk_bits=20):
    dr, di = d
    N = 1 << K
    csize = 1 << min(K, chunk_bits)
    tot = dict(fuse=0, fuse_J0=0, viol_F3=0, min_dist=10**9, max_tau=0, hist_J={}, max_J=0)
    for start in range(0, N, csize):
        idx = np.arange(start, start + csize, dtype=np.int64)
        xr = np.zeros(csize, dtype=np.int64); xi = xr.copy()
        for j in range(K):
            bit = (idx >> j) & 1
            xr += bit * PW[j][0]; xi += bit * PW[j][1]
        yr = xr + dr; yi = xi + di
        z = np.zeros(csize, dtype=np.int64)
        px, mx, py, my, J = z.copy(), z.copy(), z.copy(), z.copy(), z.copy()
        lastA = np.full(csize, -10**6, dtype=np.int64)
        t = 0
        while xr.size:
            rem = K - t
            parx = (xr + xi) & 1; pary = (yr + yi) & 1
            fx = px == 0; fy = py == 0
            stall = (fx & ((rem < 1) | ((parx == 1) & (rem < 3)))) | (fy & ((rem < 1) | ((pary == 1) & (rem < 3)))) | (rem < 1)
            keep = ~stall
            if not keep.all():
                xr, xi, px, mx, yr, yi, py, my, J, lastA = (v[keep] for v in (xr, xi, px, mx, yr, yi, py, my, J, lastA))
                if not xr.size: break
                parx = (xr + xi) & 1; pary = (yr + yi) & 1; fx = px == 0; fy = py == 0
            attivo = fx & fy & (parx != pary)
            if attivo.any():
                dist = (t - lastA)[attivo & (J > 0)]
                if dist.size: tot['min_dist'] = min(tot['min_dist'], int(dist.min()))
                J = J + attivo
                lastA = np.where(attivo, t, lastA)
            xr, xi, px, mx = vstep(xr, xi, px, mx)
            yr, yi, py, my = vstep(yr, yi, py, my)
            t += 1
            f = (xr == yr) & (xi == yi) & (mx == my)
            if f.any():
                Jf = J[f]
                tot['fuse'] += int(f.sum())
                tot['fuse_J0'] += int((Jf == 0).sum())
                tot['viol_F3'] += int((3 * (Jf - 1) >= t).sum())
                tot['max_tau'] = max(tot['max_tau'], t)
                tot['max_J'] = max(tot['max_J'], int(Jf.max()))
                for v, c in zip(*np.unique(Jf, return_counts=True)):
                    tot['hist_J'][int(v)] = tot['hist_J'].get(int(v), 0) + int(c)
                keep = ~f
                xr, xi, px, mx, yr, yi, py, my, J, lastA = (v[keep] for v in (xr, xi, px, mx, yr, yi, py, my, J, lastA))
    return tot

K = 20
t0 = time.time()
ris = {}
for d in [(1, 0), (1, 1), (5, 2), (1000, 777)]:
    r = controllo(K, d)
    ris[str(d)] = r
    print(f"d={d}: merged classes {r['fuse']} of {1<<K} ({100*r['fuse']/(1<<K):.4f} %)")
    print(f"   F1 merged with no active time before: {r['fuse_J0']}   F2 smallest distance between active times: {r['min_dist']}")
    print(f"   F3 violations of 3(J-1) < tau: {r['viol_F3']}   F4 largest merging time: {r['max_tau']} (K = {K})   largest J: {r['max_J']}")
    print(f"   number of active times before merging -> classes: {dict(sorted(r['hist_J'].items()))}   [{time.time()-t0:.0f} s]", flush=True)

# The bound: 1 - f_k(d) >= C(2m,m)/4^m with m = floor((k+2)/3), against the exact and simulated values of 1 - f_k(1)
def lim(k):
    m = (k + 2) // 3
    return float(Fraction(math.comb(2 * m, m), 4 ** m)), m
print()
esatti = {12: 744 / 4096, 16: 15924 / 65536, 20: 306320 / 2**20, 24: 5581756 / 2**24}
for k, f in esatti.items():
    b, m = lim(k)
    print(f"k={k:6d}  m={m:5d}  lower bound {b:.4f}   1 - f_k(1) exact {1-f:.4f}   0.86/sqrt(k+2) = {0.866/math.sqrt(k+2):.4f}")
for k, nonfuse in [(1024, 0.130), (32768, 0.025)]:
    b, m = lim(k)
    print(f"k={k:6d}  m={m:5d}  lower bound {b:.4f}   1 - f_k(1) simulated (earlier cells) {nonfuse:.3f}   ratio {nonfuse/b:.1f}")
json.dump(ris, open(os.path.join(os.environ.get("CS_WORKDIR", "."), ".cache", "congettura_B_limite_inferiore.json"), "w"))

# ── cell 16 · run_1b8qxegkqy7q7qnqm35dmvqw4m · succeeded ────────────────────────────────────────────
import random, math, time, json, os
from fractions import Fraction

def T_V(r, i, p, m):
    """one step V on a point: (3z+u if needed) then one division."""
    if p == 0 and ((r + i) & 1):
        s = 1 if ((r + i) % 4) == 1 else -1
        if r & 1: r, i = 3 * r + s, 3 * i
        else:     r, i = 3 * r, 3 * i + s
        return (r + i) >> 1, (i - r) >> 1, 2, m + 1
    return (r + i) >> 1, (i - r) >> 1, (p - 1 if p else 0), m

def z_casuale(K, rng):
    """z with K random digits in base pi = 1+i (Horner method)."""
    r = i = 0
    for _ in range(K):
        r, i = r - i, r + i          # multiplies by pi
        r += rng.getrandbits(1)
    return r, i

def coppia(z, d, Tmax):
    xr, xi = z; yr, yi = xr + d[0], xi + d[1]
    px = py = mx = my = 0
    J = zeri = 0; primo_zero = None; attesa = False
    for t in range(Tmax + 1):
        if px == 0 and py == 0:
            L = my - mx
            if attesa:
                attesa = False
                if L == 0:
                    zeri += 1
                    if primo_zero is None: primo_zero = J
            if L == 0 and xr == yr and xi == yi:
                return dict(tau=t, J=J, zeri=zeri, primo_zero=primo_zero, passi=t)
            if ((xr + xi) ^ (yr + yi)) & 1:
                J += 1; attesa = True
        if t == Tmax: break
        xr, xi, px, mx = T_V(xr, xi, px, mx)
        yr, yi, py, my = T_V(yr, yi, py, my)
    return dict(tau=None, J=J, zeri=zeri, primo_zero=primo_zero, passi=Tmax)

rng = random.Random(20261230)
K = 8192; Npairs = 4000; d = (1, 0)
t0 = time.time(); R = []
for n in range(Npairs):
    R.append(coppia(z_casuale(K, rng), d, K))
    if (n + 1) % 1000 == 0: print(f"{n+1} pairs  [{time.time()-t0:.0f} s]", flush=True)

print(f"\n{Npairs} pairs z, z+1 with {K} random digits, followed up to {K} division steps")
print("Proportion not merged within k steps, times root k (binomial standard error):")
tab = {}
for k in (256, 512, 1024, 2048, 4096, 8192):
    nf = sum(1 for r in R if r['tau'] is None or r['tau'] > k)
    q = nf / Npairs; se = math.sqrt(q * (1 - q) / Npairs)
    m = (k + 2) // 3; lim = float(Fraction(math.comb(2 * m, m), 4 ** m))
    tab[k] = (nf, q)
    print(f"  k={k:5d}: unmerged {nf:4d} = {100*q:5.2f} %   x sqrt(k) = {q*math.sqrt(k):.2f} +- {se*math.sqrt(k):.2f}   proved lower bound {100*lim:.2f} %")

passi = sum(r['passi'] for r in R); att = sum(r['J'] for r in R)
mu = passi / att
zeri = sum(r['zeri'] for r in R); fus = sum(1 for r in R if r['tau'] is not None)
p = fus / zeri
G_fuse = [r['zeri'] for r in R if r['tau'] is not None]
print(f"\nDivision steps per active time (sum over all the pairs): mu = {mu:.3f}   ({passi} steps, {att} active times)")
print(f"Returns to level 0 observed: {zeri}; mergings: {fus}; mergings per return p = {p:.4f} (+- {math.sqrt(p*(1-p)/zeri):.4f});  1/p = {1/p:.3f}")
print(f"Returns to zero before merging, among the merged pairs: mean {sum(G_fuse)/len(G_fuse):.3f}, largest {max(G_fuse)}")
print(f"Constant predicted by the heuristic argument (1/p)*sqrt(mu/pi) = {(1/p)*math.sqrt(mu/math.pi):.2f}")

print("\nLaw of the walk: proportion of pairs without any return to zero in the first n active times, against C(2n,n)/4^n")
for n in (1, 2, 3, 5, 10, 20, 50, 100, 200):
    dec = [r for r in R if (r['primo_zero'] is not None and r['primo_zero'] <= n) or r['J'] >= n]
    senza = sum(1 for r in dec if r['primo_zero'] is None or r['primo_zero'] > n)
    q = senza / len(dec); th = float(Fraction(math.comb(2 * n, n), 4 ** n))
    print(f"  n={n:3d}: observed {q:.4f} +- {math.sqrt(q*(1-q)/len(dec)):.4f}   theoretical {th:.4f}   (pairs decided {len(dec)} of {Npairs})")
json.dump(dict(K=K, N=Npairs, tab={str(k): v for k, v in tab.items()}, mu=mu, p=p, zeri=zeri, fus=fus), open(os.path.join(os.environ.get("CS_WORKDIR", "."), ".cache", "congettura_B_simulazione.json"), "w"))
print(f"time {time.time()-t0:.0f} s")

# ── A separate Python from here: the variables above aren't in it ──
__variables__(keep=0, names="D K N NP None Px Py SQ2 U _ a absd c d e f fused i idx j k liv m n out p passi per q r range res rng s se seed step t t0 tot v v2 viol w x y", back=0)

# ── cell 17 · run_jyc233hjg7wmdhfg7byeqe6m95 · succeeded ────────────────────────────────────────────
import random, math, json, os, time
from collections import defaultdict
SQ2 = math.sqrt(2.0)

def step(p):
    re, im = p[0], p[1]
    if p[2] == 0 and ((re + im) & 1):
        s = 1 if (re + im) % 4 == 1 else -1
        if re & 1:
            re = 3*re + s; im = 3*im
        else:
            re = 3*re; im = 3*im + s
        p[2] = 2; p[3] += 1; p[4] = (3*p[4] + 1)/SQ2
    else:
        if p[2] > 0: p[2] -= 1
        p[4] = p[4]/SQ2
    p[0] = (re + im) >> 1; p[1] = (im - re) >> 1

def run_pair(K, d, rng, Tmax):
    bits = rng.getrandbits(K)
    re = im = 0
    for j in range(K-1, -1, -1):
        re, im = re - im, re + im
        if (bits >> j) & 1: re += 1
    absd = math.hypot(d[0], d[1])
    x = [re, im, 0, 0, absd]; y = [re + d[0], im + d[1], 0, 0, absd]
    act = []; viol = 0; nlev0 = 0
    for t in range(Tmax + 1):
        if x[0] == y[0] and x[1] == y[1] and x[3] == y[3]:
            return t, act, viol, nlev0
        if x[2] == 0 and y[2] == 0:
            L = y[3] - x[3]
            if L == 0:
                nlev0 += 1
                try:
                    if math.hypot(y[0]-x[0], y[1]-x[1]) > x[4] + y[4] + 1e-9: viol += 1
                except OverflowError:
                    viol += 1
            if ((x[0] + x[1]) ^ (y[0] + y[1])) & 1:
                act.append((t, L, x[4] + y[4]))
        step(x); step(y)
    return None, act, viol, nlev0

K = 8192; NP = 4000; d = (1, 0)
rng = random.Random(20261231)
t0 = time.time()
res = [run_pair(K, d, rng, K) for _ in range(NP)]
print("pairs", NP, "digits", K, "seconds", round(time.time()-t0, 1))
fused = [r for r in res if r[0] is not None]
print("fuse", len(fused), "not merged within", K, "steps:", NP - len(fused))
print("violations of |c| <= Px+Py at the common free times of level 0:", sum(r[2] for r in res), "of", sum(r[3] for r in res))

# 1. number N of active times before merging
print("\n1. P(N >= J) * sqrt(J)   (N = active times before merging)")
for J in (4, 16, 64, 256, 512):
    yes = sum(1 for r in res if len(r[1]) >= J)
    und = sum(1 for r in res if r[0] is None and len(r[1]) < J)
    p = yes/NP; se = math.sqrt(p*(1-p)/NP)
    print(f"  J={J:4d}: {yes:5d} pairs, proportion {p:.4f}, x sqrt(J) = {p*math.sqrt(J):.3f} +- {se*math.sqrt(J):.3f}, undetermined {und}")

# jumps of the level
jc = defaultdict(int)
for r in res:
    a = r[1]
    for i in range(len(a)-1): jc[a[i+1][1] - a[i][1]] += 1
tot = sum(jc.values()); print("\njumps of the level between active times:", {k: round(v/tot, 4) for k, v in sorted(jc.items())}, "of", tot)

# 2. duration of the blocks
def v2(n):
    n = abs(n); c = 0
    while n % 2 == 0: n //= 2; c += 1
    return c
grp = defaultdict(list)
for r in res:
    a = r[1]
    for i in range(len(a)-1):
        t, L, U = a[i]; D = a[i+1][0] - t
        key = ("lev 0, log2(2+U) in", min(int(math.log2(2+U))//2*2, 12)) if L == 0 else ("lev != 0, v2 =", min(v2(L), 8))
        grp[key].append(D)
print("\n2. duration D of the blocks (from one active time to the next)")
allD = []
for key in sorted(grp):
    v = grp[key]; allD += v
    m = sum(v)/len(v); m2 = sum(q*q for q in v)/len(v)
    print(f"  {key[0]} {key[1]:2d}: n={len(v):7d} mean {m:6.2f} mean of D^2 {m2:8.1f} max {max(v)}")
print("  all: n", len(allD), "mean", round(sum(allD)/len(allD), 3), "mean D^2", round(sum(q*q for q in allD)/len(allD), 1), "max", max(allD))

# 3. one step of Φ: U(n+1) - 0.96 U(n)
print("\n3. mean of U(n+1) - 0.96*U(n), by |level| and by U(n)")
g3 = defaultdict(list)
for r in res:
    a = r[1]
    for i in range(len(a)-1):
        L = abs(a[i][1]); U = a[i][2]
        kl = "0" if L == 0 else ("1-3" if L < 4 else ("4-15" if L < 16 else "16+"))
        ku = "U<8" if U < 8 else ("8<=U<64" if U < 64 else "U>=64")
        g3[(kl, ku)].append(a[i+1][2] - 0.96*U)
for key in sorted(g3):
    v = g3[key]; print(f"  level {key[0]:5s} {key[1]:9s}: n={len(v):7d} mean {sum(v)/len(v):8.3f}")

# 4. Φ at the returns (active times with level 0)
print("\n4. U = Px+Py at the active times of level 0, by order number of the return")
def quant(v, q):
    v = sorted(v); return v[min(len(v)-1, int(q*len(v)))]
byidx = defaultdict(list); succ = defaultdict(lambda: [0, 0])
for r in res:
    a = r[1]; idx = 0; N = len(a)
    for i, (t, L, U) in enumerate(a):
        if L == 0:
            idx += 1
            kb = "1" if idx == 1 else ("2-5" if idx <= 5 else ("6-20" if idx <= 20 else "21+"))
            byidx[kb].append(U)
            if r[0] is not None or i + 2 < N:
                ku = "U<4" if U < 4 else ("4<=U<8" if U < 8 else ("8<=U<16" if U < 16 else ("16<=U<64" if U < 64 else "U>=64")))
                succ[ku][1] += 1
                if r[0] is not None and N <= i + 3: succ[ku][0] += 1
for kb in ("1", "2-5", "6-20", "21+"):
    v = byidx[kb]
    if v: print(f"  return {kb:5s}: n={len(v):6d} median {quant(v,.5):7.2f} 90% {quant(v,.9):8.2f} 99% {quant(v,.99):9.2f} max {max(v):10.1f}")
print("  proportion of returns followed by merging within two more active times, by U:")
for ku in ("U<4", "4<=U<8", "8<=U<16", "16<=U<64", "U>=64"):
    s, n = succ[ku]
    if n: print(f"    {ku:10s}: {s:5d} out of {n:6d} = {s/n:.4f}")

out = {"K": K, "NP": NP, "d": d, "seed": 20261231,
       "tau": [r[0] for r in res], "N": [len(r[1]) for r in res],
       "ritorni_U": {k: v for k, v in byidx.items()}}
os.makedirs(os.environ["CS_WORKDIR"] + "/.cache", exist_ok=True)
json.dump(out, open(os.environ["CS_WORKDIR"] + "/.cache/congettura_B_limite_superiore.json", "w"))

