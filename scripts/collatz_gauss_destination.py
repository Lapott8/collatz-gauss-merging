#!/usr/bin/env python3
# Claude Science — the python cells of one conversation, exported 2026-12-30 08:31 UTC
# assembled by Claude Science from its record of each cell (the cell's code as read back after it ran) — the code that RAN, nothing re-derived but for ACCOUNT-ID-REMOVED, which stands for an account's folder in a path, and for a cell marked kept, which stands indented inside try/except and ends with the statement that failed; run it top to bottom in one interpreter
# In this repository the comments and the printed text are translated from Italian into English; the statements are unchanged.

# ── cell 1 · run_9cjns18cxt2szwaz8m21b3hchm · succeeded ─────────────────────────────────────────────
import random, statistics, math, collections, time
def T(r,i):
    if (r+i)%2==0: return (r+i)//2,(i-r)//2
    s=1 if (r+i)%4==1 else -1
    return (3*r+s,3*i) if r%2 else (3*r,3*i+s)
CYC={}            # point of the cycle -> label of the cycle (its point of smallest modulus, canonical)
def arrivo(z, cap=200000):
    """steps of T until the first point that lies on a cycle; returns (steps, label)"""
    n=0; seen=None
    while n<cap:
        if z in CYC: return n, CYC[z]
        if seen is None and z[0]*z[0]+z[1]*z[1] < 10**6: seen={}
        if seen is not None:
            if z in seen:
                i=seen[z]; cyc=[w for w,j in seen.items() if j>=i]
                lab=min(cyc,key=lambda w:(w[0]*w[0]+w[1]*w[1],w))
                for w in cyc: CYC[w]=lab
                return i, lab
            seen[z]=n
        z=T(*z); n+=1
    return None, None
def fusione(z, lim):
    a=z; b=(z[0]+1,z[1])
    for n in range(lim+1):
        if a==b: return n
        a=T(*a); b=T(*b)
    return None
random.seed(20261230)
t0=time.time()
print("size R (|Re|,|Im| <= R) | sample | mean steps to the cycle | median | proportion merged with z+1 before reaching the cycle | merging step: median, mean (among the merged) | median merging/arrival")
RES={}
for R,N in ((10**2,20000),(10**4,20000),(10**8,10000),(10**16,6000),(10**32,3000)):
    arr=[]; fus=[]; nf=0; rat=[]
    for _ in range(N):
        z=(random.randint(-R,R),random.randint(-R,R))
        if z==(0,0): continue
        na,lab=arrivo(z); nb,labb=arrivo((z[0]+1,z[1]))
        if na is None or nb is None: nf+=1; continue
        arr.append(na)
        f=fusione(z, max(na,nb))
        if f is not None: fus.append(f); rat.append(f/max(na,1))
    RES[R]=(arr,fus)
    print(f"1e{round(math.log10(R))} | {len(arr)} | {statistics.mean(arr):.1f} | {statistics.median(arr)} | {len(fus)/len(arr):.3f} | {statistics.median(fus)}, {statistics.mean(fus):.1f} | {statistics.median(rat):.3f} | not arrived {nf}")
print("cycles found:", len(set(CYC.values())), "time", round(time.time()-t0),"s")
cnt=collections.Counter()
for R in RES: pass
labs=collections.Counter(CYC.values()); print({k:v for k,v in labs.items()})

# ── cell 2 · run_7x4ph8w64dkqz1jyqt2yp7616c · succeeded ─────────────────────────────────────────────
import random, statistics, math, collections, time
if 'arrivo' not in globals(): raise RuntimeError("run the first cell again")
random.seed(301226)
t0=time.time()
TAB=[]
for R,N in ((10**2,20000),(10**4,20000),(10**8,10000),(10**16,6000),(10**32,3000)):
    dest=collections.Counter(); arr=[]; dopo=[]; frac=[]; stesso=0; nfus=0; tot=0; lnz=[]
    for _ in range(N):
        z=(random.randint(-R,R),random.randint(-R,R))
        if z==(0,0) or z==(-1,0): continue
        na,la=arrivo(z); nb,lb=arrivo((z[0]+1,z[1]))
        tot+=1; dest[nome(la)]+=1; arr.append(na); lnz.append(0.5*math.log(z[0]**2+z[1]**2))
        if la==lb: stesso+=1
        f=fusione(z, max(na,nb))
        if f is not None:
            nfus+=1; dopo.append(max(na,nb)-f)
    prev=5/math.log(4/3)*statistics.mean(lnz)
    se=statistics.pstdev(arr)/math.sqrt(len(arr)); sed=statistics.pstdev(dopo)/math.sqrt(len(dopo))
    TAB.append((R,tot,statistics.mean(arr),se,prev,nfus/tot,stesso/tot,statistics.mean(dopo),sed,statistics.median(dopo),dict(dest)))
    print(f"R=1e{round(math.log10(R))} n={tot} | arrival at the cycle {statistics.mean(arr):.1f} ± {se:.1f} (rule {prev:.1f}, difference {prev-statistics.mean(arr):.1f}) | merged before the cycle {nfus/tot:.3f} | same cycle {stesso/tot:.3f} | from merging to the cycle: mean {statistics.mean(dopo):.1f} ± {sed:.1f}, median {statistics.median(dopo)}")
    print("    destination:", {k: round(v/tot,4) for k,v in dest.most_common()})
print("time", round(time.time()-t0), "s")

# exact count: all the points of the square |Re|,|Im| <= R, with memory of the destinations
DEST={}
for w,l in CYC.items(): DEST[w]=l
def destinazione(z):
    path=[]
    while z not in DEST:
        path.append(z); z=T(*z)
        if len(path)>100000: raise RuntimeError("too long")
    l=DEST[z]
    for w in path: DEST[w]=l
    return l
t0=time.time()
print("\nexact count by squares (zero excluded):")
for R in (25,50,100,200,400,800):
    c=collections.Counter()
    for a in range(-R,R+1):
        for b in range(-R,R+1):
            if a==0 and b==0: continue
            c[nome(destinazione((a,b)))]+=1
    tot=sum(c.values())
    print(f"R={R} points={tot}", {k:(v, round(100*v/tot,3)) for k,v in c.most_common()}, f"[{round(time.time()-t0)} s]")
print("distinct cycles seen:", len(set(DEST.values())))

# ── cell 3 · run_42fhcnq0ym4hse39852dz6v4m0 · succeeded ─────────────────────────────────────────────
R=800
classico={(-1,0),(0,-1)}
dentro=set(); linee=set()
for a in range(-R,R+1):
    for b in range(-R,R+1):
        if a==0 and b==0: continue
        if DEST[(a,b)] in classico: dentro.add((a,b))
        if a==0 or b==0 or abs(a)==abs(b): linee.add((a,b))
print("points that end in the two cycles of length 10:", len(dentro), "| points on axes and diagonals:", len(linee), "| equal sets:", dentro==linee)
# which points go to the cycle of 1 (which contains 1+i) and which to the cycle of i
c1=[z for z in linee if DEST[z]==(-1,0)]; ci=[z for z in linee if DEST[z]==(0,-1)]
def tipo(z):
    a,b=z
    return "real axis" if b==0 else "imaginary axis" if a==0 else "diagonal a=b" if a==b else "diagonal a=-b"
import collections
print("cycle of 1 and 1+i:", collections.Counter(tipo(z) for z in c1))
print("cycle of i:", collections.Counter(tipo(z) for z in ci))
# on the real integers the rule becomes: n odd -> 3n+1 if n = 1 mod 4, 3n-1 if n = 3 mod 4
print("example T(5) =", T(5,0), " T(7) =", T(7,0), " T(4) =", T(4,0), " T(2-2i) =", T(2,-2))
# the two cycles of length 32 and one of length 21, for reference
def ciclo(z):
    out=[z]; w=T(*z)
    while w!=z: out.append(w); w=T(*w)
    return out
for lab in ((-2,-1),(-5,-2),(-19,-6)):
    c=ciclo(lab); print(lab, "length", len(c), "largest modulus^2", max(a*a+b*b for a,b in c), "first points", c[:6])
# mean steps to the cycle for the points on the axes (almost classical rule), R=800
import statistics
print("mean steps to the cycle, real points 1..800:", round(statistics.mean(arrivo((n,0))[0] for n in range(1,801)),1))

# ── cell 4 · run_ycqnjsad94acrm1nzbmak72fx5 · succeeded ─────────────────────────────────────────────
import random, statistics, math, collections, time
if 'arrivo' not in globals(): raise RuntimeError("run the first cell again")
t0=time.time()
# ---------- QUESTION 2: z and z+n ----------
random.seed(3012262)
R=10**32; N=1500
print("pairs z, z+n with |Re z|,|Im z| <= 1e32 (mean trip to the cycle about 1250 steps), 1500 pairs per row")
print("n | merged before the cycle | merging step: median, quartiles | unmerged x root(steps of the trip)")
D2={}
for d in (1, 2, 3, 10, 100, 10**3, 10**6, 10**12, 10**24):
    fus=[]; tot=0; viaggio=[]
    for _ in range(N):
        z=(random.randint(-R,R),random.randint(-R,R))
        a=z; b=(z[0]+d,z[1])
        na,_l=arrivo(a); nb,_l=arrivo(b); lim=max(na,nb); viaggio.append(lim)
        f=None
        for n in range(lim+1):
            if a==b: f=n; break
            a=T(*a); b=T(*b)
        tot+=1
        if f is not None: fus.append(f)
    q=statistics.quantiles(fus,n=4) if len(fus)>3 else [float('nan')]*3
    D2[d]=(len(fus)/tot, q)
    print(f"{d:.0e} | {len(fus)/tot:.3f} | {q[1]:.0f} ({q[0]:.0f} - {q[2]:.0f}) | {(1-len(fus)/tot)*math.sqrt(statistics.mean(viaggio)):.2f}")
print("time", round(time.time()-t0), "s")

# ---------- QUESTION 3: changing the added term ----------
def unita(r,i):
    s=1 if (r+i)%4==1 else -1
    return (s,0) if r%2 else (0,s)
def fa_regola(mult, cu):
    """z even: z/pi; z odd: mult*z + cu*u(z), with cu a Gaussian integer (cr,ci); cu=None: always add 1"""
    def Tg(r,i):
        if (r+i)%2==0: return (r+i)//2,(i-r)//2
        if cu is None: return mult*r+1, mult*i
        ur,ui=unita(r,i); cr,ci=cu
        return mult*r+cr*ur-ci*ui, mult*i+cr*ui+ci*ur
    return Tg
def prova(Tg, R=200, cap=3000, grande=10**40):
    """all the odd and even points of the square |Re|,|Im|<=R: proportion that enters a cycle, proportion that exceeds 1e40 in modulus^2"""
    cicli={}; finiti=0; esplosi=0; incerti=0; tot=0; divs=[]
    for a in range(-R,R+1,7):
        for b in range(-R,R+1,7):
            if a==0 and b==0: continue
            z=(a,b); seen={}; n=0; tot+=1; esito=None
            while n<cap:
                if z in seen:
                    i0=seen[z]; cyc=[w for w,j in seen.items() if j>=i0]
                    lab=min(cyc,key=lambda w:(w[0]*w[0]+w[1]*w[1],w)); cicli[lab]=len(cyc); esito='c'; break
                if z[0]*z[0]+z[1]*z[1]>grande: esito='e'; break
                seen[z]=n; z=Tg(*z); n+=1
            if esito=='c': finiti+=1
            elif esito=='e': esplosi+=1
            else: incerti+=1
    return finiti/tot, esplosi/tot, incerti/tot, len(cicli), tot
def divisioni_medie(Tg, n=4000, seed=5):
    """mean number of divisions by pi after an odd step, on large random odd points"""
    rnd=random.Random(seed); tot=0
    for _ in range(n):
        while True:
            z=(rnd.randint(-10**30,10**30),rnd.randint(-10**30,10**30))
            if (z[0]+z[1])%2: break
        w=Tg(*z); k=0
        while (w[0]+w[1])%2==0 and w!=(0,0): w=((w[0]+w[1])//2,(w[1]-w[0])//2); k+=1
        tot+=k
    return tot/n
print("\nCOMPLEX PLANE, grid of", len(range(-200,201,7))**2-0, "starting points (step 7 in the square 200): rule | mean divisions per round | mean factor on the modulus per round | end in a cycle | blow up | undecided | cycles seen")
VAR=[("3z + u(z)  (ours)",3,(1,0)), ("3z + 5u(z)",3,(5,0)), ("3z - 3u(z)",3,(-3,0)), ("3z + 9u(z)",3,(9,0)), ("3z + 3u(z)",3,(3,0)), ("3z - u(z)",3,(-1,0)), ("3z + i*u(z)",3,(0,1)), ("3z + 1 (always 1)",3,None), ("3z + 2u(z) (odd result)",3,(2,0)), ("5z - u(z)",5,(-1,0)), ("5z + 3u(z)",5,(3,0)), ("7z + u(z)",7,(1,0))]
for nome_v,mult,cu in VAR:
    Tg=fa_regola(mult,cu)
    try: dm=divisioni_medie(Tg)
    except Exception as e: dm=float('nan')
    fatt=mult/(2**(dm/2)) if dm==dm else float('nan')
    f,e,inc,nc,tot=prova(Tg)
    print(f"{nome_v:32s} | {dm:5.2f} | {fatt:5.2f} | {f:.3f} | {e:.3f} | {inc:.3f} | {nc}")
print("time", round(time.time()-t0), "s")

# ---------- Classical Collatz: n odd -> m*n + q ----------
print("\nINTEGERS (classical), n from 1 to 20000: rule | end in a cycle | exceed 1e60 | cycles seen (minimum of each)")
for m,q in ((3,1),(3,3),(3,5),(3,7),(3,101),(3,2),(5,1),(7,1)):
    cic=set(); fin=0; esp=0
    for n0 in range(1,20001):
        n=n0; seen=set(); es=None
        for _ in range(100000):
            if n in seen:
                c=[n]; w=(m*n+q) if n%2 else n//2
                while w!=n: c.append(w); w=(m*w+q) if w%2 else w//2
                cic.add(min(c)); es='c'; break
            if n>10**60: es='e'; break
            seen.add(n); n=(m*n+q) if n%2 else n//2
        fin+= es=='c'; esp+= es=='e'
    print(f"{m}n+{q} | {fin/20000:.4f} | {esp/20000:.4f} | {len(cic)} {sorted(cic)[:8]}")
print("time", round(time.time()-t0), "s")

