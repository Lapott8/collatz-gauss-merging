#!/usr/bin/env python3
# Claude Science — the python cells of one conversation, exported 2026-12-29 22:19 UTC
# assembled by Claude Science from its record of each cell (the cell's code as read back after it ran) — the code that RAN, nothing re-derived but for ACCOUNT-ID-REMOVED, which stands for an account's folder in a path, and for a cell marked kept, which stands indented inside try/except and ends with the statement that failed; run it top to bottom in one interpreter
# In this repository the comments and the printed text are translated from Italian into English; the statements are unchanged.

# ── cell 1 · run_92ggt82szsj5v6mtxw28h8v4je · succeeded ─────────────────────────────────────────────

import time, random, os, math
from collections import defaultdict
# State of the pair: large = 6^D * small + b (b integer, D>=0). fl=1: "small" has just come out of a 3x+1 step, so it is even.
P6=[1]
def p6(D):
    while len(P6)<=D: P6.append(P6[-1]*6)
    return P6[D]
def step(D,b,p):           # p = parity of "small"; one step for both
    if D==0:
        q=p^(b&1)
        if p==0 and q==0: return 0,b//2,0
        if p==1 and q==1: return 0,3*b,1
        if p==0: return 1,3*b+1,0      # y=x+b odd, x=2x' -> 3y+1 = 6x'+3b+1
        return 1,1-3*b,0               # the two roles are swapped
    q=b&1
    if p==0: return (D,b//2,0) if q==0 else (D+1,3*b+1,0)
    if q==0: return D-1,(b-2*p6(D-1))//2,1
    return D,3*b+1-p6(D),1
# exact: integer weights over 2^k
def exact(d,K,cap=3_000_000):
    cur={(0,d):1}; merged=0; out=[]
    for k in range(1,K+1):
        nxt=defaultdict(int); merged*=2
        for (D,b),w in cur.items():
            for p in (0,1):
                s=step(D,b,p)
                if s[2] and not(s[0]==0 and s[1]==0): s=step(s[0],s[1],0)   # forced even step
                if s[0]==0 and s[1]==0: merged+=w
                else: nxt[(s[0],s[1])]+=w
        cur=nxt; out.append((k,merged/2**k,len(cur)))
        if len(cur)>cap: break
    return out
t=time.time(); ex=exact(1,40,1_500_000); print(round(time.time()-t,1),"s")
for k,f,m in ex: print(k,round(100*f,3),m)
def sim(seed,K,n,d=1):
    r=random.Random(seed); res=[]
    for _ in range(n):
        D,b=0,d; k=0; hit=0
        while k<K:
            bits=r.getrandbits(64)
            for _ in range(64):
                k+=1
                D,b,fl=step(D,b,bits&1); bits>>=1
                if fl and (D or b): D,b,fl=step(D,b,0)
                if D==0 and b==0: hit=1;break
            if hit: break
        res.append(k if hit else 0)
    return res
t=time.time(); R0=sim(1,1024,3000); print("sim",round(time.time()-t,1),"s, cpu",os.cpu_count())
for k in (8,16,32,64,128,256,512,1024): print(k,round(100*sum(0<x<=k for x in R0)/len(R0),2))

# ── cell 2 · run_wvq0jnad719aza8qqx141z094q · succeeded ─────────────────────────────────────────────

import os, sys, time, importlib, math
src='''# Collatz: merging of n and n+1, followed as a pair  large = 6^D * small + b
import random
P6=[1]
def p6(D):
    while len(P6)<=D: P6.append(P6[-1]*6)
    return P6[D]
def step(D,b,p):  # p = parity of the small one; one Collatz step for both
    if D==0:
        q=p^(b&1)
        if p==0 and q==0: return 0,b//2,0
        if p==1 and q==1: return 0,3*b,1
        if p==0: return 1,3*b+1,0
        return 1,1-3*b,0
    q=b&1
    if p==0: return (D,b//2,0) if q==0 else (D+1,3*b+1,0)
    if q==0: return D-1,(b-2*p6(D-1))//2,1
    return D,3*b+1-p6(D),1
def sim(seed,K,n,d=1):  # random classes modulo 2^K: at which k they merge (0 = never)
    r=random.Random(seed); res=[]
    for _ in range(n):
        D,b=0,d; k=0; hit=0
        while k<K:
            bits=r.getrandbits(64)
            for _ in range(64):
                k+=1
                D,b,fl=step(D,b,bits&1); bits>>=1
                if fl and (D or b): D,b,fl=step(D,b,0)
                if D==0 and b==0: hit=1;break
            if hit: break
        res.append(k if hit else 0)
    return res
def job(s): return sim(s,2**20,50)
def direct(a):  # true numbers of B bits, step by step
    s,B,n=a; r=random.Random(s); mg=0
    for _ in range(n):
        x=r.getrandbits(B)|(1<<(B-1)); y=x+1
        while x!=y and x>1 and y>1:
            x=3*x+1 if x&1 else x>>1
            y=3*y+1 if y&1 else y>>1
        mg+= x==y and x>1
    return B,n,mg
'''
open(os.environ["CS_WORKDIR"]+"/fusione_collatz.py","w").write(src)
sys.path.insert(0,os.environ["CS_WORKDIR"]); import fusione_collatz as fc; importlib.reload(fc)
import multiprocessing as mp, numpy as np
ctx=mp.get_context("fork"); t=time.time()
with ctx.Pool(4) as pool:
    dr=pool.map(fc.direct,[(1000+i,B,m) for B,m in ((20,5000),(200,1000),(1000,250),(3000,60)) for i in range(8)],chunksize=1); print("direct",round(time.time()-t,1),"s",flush=True)
    big=[x for r in pool.imap_unordered(fc.job,range(100,220)) for x in r]
print("sim",len(big),round(time.time()-t,1),"s")
os.makedirs(os.environ["CS_WORKDIR"]+"/.cache",exist_ok=True)
big=np.array(big); np.save(os.environ["CS_WORKDIR"]+"/.cache/fusione.npy",big)
KS=2**np.arange(3,21); f=np.array([np.mean((big>0)&(big<=k)) for k in KS]); se=np.sqrt(f*(1-f)/len(big))
for k,x,e in zip(KS,f,se): print(k,round(100*x,2),"+-",round(196*e,2),"| unmerged*sqrt(k)",round((1-x)*k**.5,2))
for B in (20,200,1000,3000):
    n=sum(a[1] for a in dr if a[0]==B); m=sum(a[2] for a in dr if a[0]==B); q=m/n; k=B/(1-math.log2(3)/2)
    print("numbers of",B,"bits: merged",round(100*q,2),"+-",round(196*(q*(1-q)/n)**.5,2),"n",n,"| predicted at k=",round(k),round(100*np.mean((big>0)&(big<=k)),2))

