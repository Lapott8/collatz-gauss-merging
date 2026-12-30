#!/usr/bin/env python3
# Claude Science — the python cells of one conversation, exported 2026-12-29 21:51 UTC
# assembled by Claude Science from its record of each cell (the cell's code as read back after it ran) — the code that RAN, nothing re-derived but for ACCOUNT-ID-REMOVED, which stands for an account's folder in a path, and for a cell marked kept, which stands indented inside try/except and ends with the statement that failed; run it top to bottom in one interpreter
# In this repository the comments and the printed text are translated from Italian into English; the statements are unchanged.

# ── cell 1 · run_cm9xyxfd4zq3k7aewtwrkw6ecw · succeeded ─────────────────────────────────────────────

import numpy as np, time
from collections import Counter
t0=time.time()
N=10**6
st=np.full(N+1,-1,dtype=np.int32); st[1]=0
for n in range(2,N+1):
    x=n;c=0
    while x>=n:
        if x&1: x=(3*x+1)>>1; c+=2
        else: x>>=1; c+=1
    st[n]=c+st[x]
print("steps computed",round(time.time()-t0,1),"s; check 27:",st[27])
print("N | proportions of steps mod 3 | % pairs cycle 1+i | % pairs with the same number of steps")
for M in (10,100,1000,10**4,10**5,10**6):
    s=st[1:M+1]; q=np.bincount(s%3,minlength=3)/M; e=np.bincount(s)/M
    print(M,np.round(100*q,2),round(100*(q**2).sum(),2),round(100*(e**2).sum(),3))
print("distance d: % pairs (n,n+d) in phase mod 3 | % same number of steps")
D=list(range(1,17))+[32,64,100,1000,10000]
for d in D:
    a,b=st[1:N+1-d],st[1+d:N+1]; print(d,round(100*np.mean(a%3==b%3),2),round(100*np.mean(a==b),2))
# guaranteed families: n=2^k m+r and n+d followed as linear forms A m + B
def fam(d,k):
    mod=1<<k; good=np.zeros(mod,bool); first={}
    for r in range(mod):
        A,B=mod,r; C,E=mod,r+d
        for j in range(1,3*k):
            if A&1 or C&1: break      # parity no longer decided by the class
            if B&1: A*=3; B=3*B+1
            else: A//=2; B//=2
            if E&1: C*=3; E=3*E+1
            else: C//=2; E//=2
            if A==C and B==E: good[r]=True; first[r]=j; break
    return good,first
for d in (1,2,3,4,5,6,8):
    out=[]
    for k in (3,4,6,8,10,12,14,16): out.append((k,round(100*fam(d,k)[0].mean(),2)))
    print("d",d,"% guaranteed by modulus 2^k",out)
# minimal families for d=1
seen=[]
for k in range(2,9):
    g,f=fam(1,k)
    for r in np.flatnonzero(g):
        if not any((r-r0)%(1<<k0)==0 for k0,r0,_ in seen): seen.append((k,int(r),f[r]))
print("families d=1 (k,r,steps to merging):",seen)
# numerical check of the families up to N
for k,r,j in seen:
    n=np.arange(r+(1<<k),N,1<<k); assert np.all(st[n]==st[n+1]),(k,r)
# dependence on n mod 2^k, 3^k
for m in (2,3,4,5,8,9,16,27,32):
    P=np.array([[np.mean(st[np.arange(r if r else m,N+1,m)]%3==c) for c in range(3)] for r in range(m)]); print("mod",m,"min/max proportions",P.min().round(3),P.max().round(3))
L=[(1,)]; run=1;best=(1,1)
same=(st[2:]==st[1:-1]); 
c=0
for i,v in enumerate(same,1):
    c=c+1 if v else 0
    if c+1>best[0]: best=(c+1,i-c+1)
print("longest run of consecutive numbers with equal steps (length, start):",best, st[best[1]])
print("small groups:",{k:[n for n in range(1,41) if st[n]%3==k] for k in range(3)})

# ── cell 2 · run_k9dvay2275etbjje2tpm5azba1 · succeeded ─────────────────────────────────────────────

import os
try:  # load Claude Science's figure helpers
    exec(open(os.environ["CS_PLUGINS"] + "/claude-science/skills/sci-core-figure-style/kernel.py", "rb").read())
except (KeyError, OSError):
    print("figure helpers not loaded")
    apply_figure_style = set_frame = panel_letter = goodness_arrow = check_figure = render_check = panel_crops = lambda *a, **k: {}
import matplotlib.pyplot as plt, shutil
from matplotlib.colors import ListedColormap
from matplotlib.patches import Patch
apply_figure_style(sizes=(11,10,9))
B,O,G="#1F5FA8","#C4560A","#6B6B6B"
print("steps of 4 and 5:",st[4],st[5],"; of 2 and 3:",st[2],st[3])
for r,m in ((4,8),(2,16)):
    n=np.arange(r,N-1,m); assert np.all(st[n]%3==st[n+1]%3); assert np.all(st[n[1:]]==st[n[1:]+1])
n=np.arange(1,N//8+1); assert np.all(st[8*n]==st[n]+3)
ds=np.unique(np.round(np.logspace(0,5,60)).astype(int))
p3=[100*np.mean(st[1:N+1-d]%3==st[1+d:]%3) for d in ds]; pe=[100*np.mean(st[1:N+1-d]==st[1+d:]) for d in ds]
print([(int(d),round(x,1),round(y,1)) for d,x,y in zip(ds,p3,pe)][::6])
fig,(a,b)=plt.subplots(1,2,figsize=(9.6,4.9),layout="constrained")
a.plot(ds,p3,color=B,marker="o",ms=3.5,label="in phase: cycle of 1 + i"); a.plot(ds,pe,color=O,marker="s",ms=3.5,ls="--",label="same number of steps")
a.axhline(100/3,color=G,lw=1,ls=":",label="pure chance: 33.3%")
a.set(xscale="log",ylim=(0,72),xlabel="Distance between a and b",ylabel="Pairs (%)",title="The closer a and b are, the more they are in sync"); a.legend(loc="upper right")
R=96; I,J=np.meshgrid(np.arange(1,R+1),np.arange(1,R+1)); M=np.where(st[I]==st[J],2,np.where(st[I]%3==st[J]%3,1,0))
b.imshow(M,origin="lower",extent=(.5,R+.5,.5,R+.5),cmap=ListedColormap(["#EDEDED","#7FA6D1",O]),interpolation="nearest")
b.set(xlabel="a (real part)",ylabel="b (imaginary part)",title="Pairs in sync up to 96",xticks=[1,24,48,72,96],yticks=[1,24,48,72,96])
b.legend(handles=[Patch(fc=O,label="same steps"),Patch(fc="#7FA6D1",label="only in phase"),Patch(fc="#EDEDED",ec=G,lw=.5,label="not in phase")],loc="upper center",bbox_to_anchor=(.5,-.15),ncols=3,columnspacing=1,handlelength=1.2)
# Shows: collatz_sincronia.png: Collatz synchrony: on the left pairs in sync (%) against the distance between a and b; on the right a map of the pairs up to 96. At distance 1, 62.2% are in phase, at distance 10,000, 33.1%.
# Methods: collatz_sincronia.png
# 1. I counted the steps down to 1 for every number up to one million.
# 2. A pair is in phase if the two counts give the same remainder on division by 3.
# 3. For each distance I counted all the available pairs, without sampling.
# 4. The map shows every pair from 1 to 96.
fig.savefig("collatz_sincronia.png"); check_figure(fig,"collatz_sincronia.png",final_width_in=9.6,min_pt=8); plt.close(fig)
shutil.copy("collatz_sincronia.png","/mnt/project-files/collatz/collatz_sincronia.png")

