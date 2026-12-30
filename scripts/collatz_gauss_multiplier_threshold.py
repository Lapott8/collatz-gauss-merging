#!/usr/bin/env python3
# Claude Science — the python cells of one conversation, exported 2026-12-30 08:53 UTC
# assembled by Claude Science from its record of each cell (the cell's code as read back after it ran) — the code that RAN, nothing re-derived but for ACCOUNT-ID-REMOVED, which stands for an account's folder in a path, and for a cell marked kept, which stands indented inside try/except and ends with the statement that failed; run it top to bottom in one interpreter
# In this repository the comments and the printed text are translated from Italian into English; the statements are unchanged.

# ── cell 1 · run_x6xpbchbqc213etzx9gnfbed1n · succeeded ─────────────────────────────────────────────
import random, math, time, os, pickle
from collections import Counter
t0=time.time()
def unit(a,b):
    s=1 if (a+b)%4==1 else -1
    return (s,0) if a%2 else (0,s)
def vpi(a,b):
    v=0
    while (a,b)!=(0,0) and (a+b)%2==0:
        a,b=(a+b)//2,(b-a)//2; v+=1
    return v
def mul(p,q): return (p[0]*q[0]-p[1]*q[1], p[0]*q[1]+p[1]*q[0])
RULES=[("3z+u",(3,0),(1,0)),("5z-u",(5,0),(-1,0)),("(2+i)z+i*u",(2,1),(0,1)),("(1+2i)z+u",(1,2),(1,0)),
       ("(3+2i)z-u",(3,2),(-1,0)),("(3-2i)z-u",(3,-2),(-1,0)),("(4+i)z-i*u",(4,1),(0,-1)),("(1+4i)z-u",(1,4),(-1,0)),("(5+2i)z+u",(5,2),(1,0))]
def step(a,b,m,c):
    if (a+b)%2==0: return (a+b)//2,(b-a)//2,0
    u=unit(a,b); x=mul(m,(a,b)); y=mul(c,u)
    return x[0]+y[0], x[1]+y[1], 1
out={}
print("rule | v_pi(m+c) | |m| | predicted factor |m|/4 | divisions per round (large points) | proportion of rounds with 3,4,5,6 divisions | measured factor")
for name,m,c in RULES:
    v=vpi(m[0]+c[0],m[1]+c[1]); am=math.hypot(*m)
    # (1) law of the rounds on large random points: 300 points of 400 bits, 300 rounds each
    rnd=random.Random(7); cnt=Counter(); giri=0; div=0
    for _ in range(300):
        a=rnd.getrandbits(400)-(1<<399); b=rnd.getrandbits(400)-(1<<399)
        while (a+b)%2==0: a,b,_o=step(a,b,m,c)
        for g in range(300):
            a,b,_o=step(a,b,m,c); d=0
            while (a+b)%2==0:
                a,b,_o=step(a,b,m,c); d+=1
            cnt[d]+=1; giri+=1; div+=d
    dpg=div/giri; fmis=am/2**(dpg/2)
    q=[cnt[k]/giri for k in (3,4,5,6)]
    print(f"{name:12s} | {v} | {am:.3f} | {am/4:.3f} | {dpg:.3f} | {q[0]:.3f} {q[1]:.3f} {q[2]:.3f} {q[3]:.3f} | {fmis:.3f}", flush=True)
    out[name]=dict(v=v,am=am,dpg=dpg,q=q,fmis=fmis,giri=giri)
print("time", round(time.time()-t0),"s")
# (2) fate of the orbits: grid |Re|,|Im| <= 12, modulus threshold 10^40, cap 400,000 steps
print("\nrule | points | in a cycle | beyond 10^40 | undecided | distinct cycles | lengths of the cycles")
LIM=10**80; SMALL=10**8
for name,m,c in RULES:
    cyc={}; nin=nout=nund=0; npt=0
    for A in range(-12,13):
        for B in range(-12,13):
            if A==0 and B==0: continue
            npt+=1; a,b=A,B; seen={}; fate=None
            for t in range(400000):
                n2=a*a+b*b
                if n2>LIM: fate="out"; break
                if n2<SMALL:
                    if (a,b) in seen:
                        # rebuild the cycle
                        x,y=a,b; pts=[]
                        while True:
                            pts.append((x,y)); x,y,_o=step(x,y,m,c)
                            if (x,y)==(a,b): break
                        key=min(pts); cyc[key]=len(pts); fate="cyc"; break
                    seen[(a,b)]=t
                a,b,_o=step(a,b,m,c)
            if fate=="cyc": nin+=1
            elif fate=="out": nout+=1
            else: nund+=1
    L=sorted(cyc.values())
    print(f"{name:12s} | {npt} | {nin/npt:.3f} | {nout/npt:.3f} | {nund/npt:.3f} | {len(cyc)} | {L[:14]}{' ...' if len(L)>14 else ''}", flush=True)
    out[name].update(npt=npt,nin=nin,nout=nout,nund=nund,cicli=dict(cyc))
    print("   time", round(time.time()-t0),"s", flush=True)
os.makedirs(os.environ["CS_WORKDIR"]+"/.cache",exist_ok=True)
pickle.dump(out,open(os.environ["CS_WORKDIR"]+"/.cache/soglia_moltiplicatore.pkl","wb"))

