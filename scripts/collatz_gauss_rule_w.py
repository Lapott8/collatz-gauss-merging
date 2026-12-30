#!/usr/bin/env python3
# Claude Science — the python cells of one conversation, exported 2026-12-30 08:38 UTC
# assembled by Claude Science from its record of each cell (the cell's code as read back after it ran) — the code that RAN, nothing re-derived but for ACCOUNT-ID-REMOVED, which stands for an account's folder in a path, and for a cell marked kept, which stands indented inside try/except and ends with the statement that failed; run it top to bottom in one interpreter
# In this repository the comments and the printed text are translated from Italian into English; the statements are unchanged.

# ── cell 1 · run_j1gvgt300q2jvnmdkqwe9r3d8c · succeeded ─────────────────────────────────────────────
import collections, itertools, time
def unita(r,i):
    s=1 if (r+i)%4==1 else -1
    return (s,0) if r%2 else (0,s)
def mul(a,b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def divpi(z):
    assert (z[0]+z[1])%2==0, z
    return ((z[0]+z[1])//2,(z[1]-z[0])//2)
def val(z, cap=60):
    if z==(0,0): return cap
    k=0
    while (z[0]+z[1])%2==0: z=divpi(z); k+=1
    return k
def cifra(z,j):
    for _ in range(j): z=((z[0]+z[1])//2,(z[1]-z[0])//2) if (z[0]+z[1])%2==0 else ((z[0]-1+z[1])//2,(z[1]-z[0]+1)//2)
    return (z[0]+z[1])%2
U=[(1,0),(-1,0),(0,1),(0,-1)]
def v2(n):
    k=0
    while n%2==0: n//=2; k+=1
    return k
t0=time.time()
viol=0; casi=0
TAB=collections.defaultdict(collections.Counter)   # (type, w - 3 with respect to a) -> distribution of w'' - reference
fresche=collections.Counter(); nfres=0
W1=collections.Counter()
for k in range(0,13):
    P3=3**k; eps=1 if k%2==0 else -1; Q=(P3-eps)//4
    a = 10**6 if k==0 else (1 if k%2 else 1+2*v2(k))
    for cr in range(-48,49):
        for ci in range(-48,49):
            if (cr+ci)%2 or (cr,ci)==(0,0): continue
            c=(cr,ci); w=val(c)
            quattro=[]
            for u in U:
                x=u                                   # an odd point with unit u (the parity of c'' depends only on u: waiting3_unit)
                y=(P3*x[0]+c[0], P3*x[1]+c[1]); uy=unita(*y)
                N=(3*c[0]+uy[0]-P3*u[0], 3*c[1]+uy[1]-P3*u[1])
                c2=divpi(divpi(divpi(N))); casi+=1
                w2=val(c2); quattro.append((w2,c2))
                if w>=3:
                    # closed formula: c'' = 3c/pi^3 + pi*Q*u
                    t=divpi(divpi(divpi((3*c[0],3*c[1])))); f=mul((1,1),(Q*u[0],Q*u[1]))
                    if (t[0]+f[0],t[1]+f[1])!=c2: viol+=1
            ws=sorted(q[0] for q in quattro)
            if w>=3:
                if w-3<a: atteso=[w-3]*4; ok = ws==atteso; TAB[('w>=3, w-3<a',)][tuple(x-(w-3) for x in ws)]+=1
                elif w-3>a: ok = ws==[a]*4; TAB[('w>=3, w-3>a',)][tuple(x-a for x in ws)]+=1
                else:
                    ok = ws[0]==a+1 and ws[1]==a+1 and ws[2]==a+2 and ws[3]>=a+3; TAB[('w>=3, w-3=a (resonance)',)][tuple(min(x-a,3) for x in ws)]+=1
                if not ok: viol+=1
                if a==1:   # digits 2 and 3 of c'' fresh and uniform
                    coppie=sorted((cifra(q[1],2),cifra(q[1],3)) for q in quattro); nfres+=1
                    fresche[tuple(coppie)]+=1
            elif w==2:
                ok = ws[0]==0 and ws[1]==0 and ws[2]==1 and ws[3]>=2; TAB[('w=2',)][tuple(min(x,2) for x in ws)]+=1
                if not ok: viol+=1
            else:
                W1[(a if a<10**6 else 'inf', tuple(min(x,4) for x in ws))]+=1
                if not (ws[0]==0 and ws[1]==0 and ws[2]>=1): viol+=1
print("cases", casi, "violazioni", viol, "time", round(time.time()-t0),"s")
for kx,v in TAB.items(): print(kx, dict(v))
print("odd levels, w>=3: pairs (digit 2, digit 3) of c'' over the four units:", dict(fresche), "su", nfres)
print("w=1: (a, sorted values of w'' over the four units, capped at 4) -> cases")
for kx,v in sorted(W1.items(), key=lambda t:(str(t[0][0]),t[0][1])): print("  ",kx, v)

