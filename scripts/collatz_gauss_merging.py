# Collatz-type map T on the Gaussian integers: z/(1+i) if divisible, otherwise 3z+u. Merging of z and z+d at the same step.
import random
def fondi(a,b,da,db,kmax,stop=0):
    # returns (k,steps,c) : k = how many digits in base 1+i are needed to guarantee the merging; 0 if they do not merge
    c,d=a+da,b+db; e=g=0; need=0; j=0
    while a!=c or b!=d:
        if (a+b)&1:
            need=max(need,e+3); s=1 if (a+b)&3==1 else -1
            if a&1: a,b=3*a+s,3*b
            else: a,b=3*a,3*b+s
        else:
            need=max(need,e+1); e+=1; a,b=(a+b)>>1,(b-a)>>1
        if (c+d)&1:
            need=max(need,g+3); s=1 if (c+d)&3==1 else -1
            if c&1: c,d=3*c+s,3*d
            else: c,d=3*c,3*d+s
        else:
            need=max(need,g+1); g+=1; c,d=(c+d)>>1,(d-c)>>1
        j+=1
        if need>kmax: return 0,j
        if stop and (abs(a)+abs(b)<stop or abs(c)+abs(d)<stop): return 0,j
    return need,j
def esatto(arg):
    K,da,db,lo,hi=arg; R=1<<(K//2); cnt=[0]*(K+1)
    for a in range(lo,hi):
        for b in range(R):
            k,_=fondi(a,b,da,db,K)
            cnt[k]+=1
    return cnt
def simula(arg):
    seed,K,n,da,db=arg; r=random.Random(seed)
    return [fondi(r.getrandbits(K),r.getrandbits(K),da,db,2*K)[0] for _ in range(n)]
def veri(arg):  # true numbers of B bits, down to the region of the cycles
    seed,B,n,da,db=arg; r=random.Random(seed); m=0
    for _ in range(n):
        a=r.getrandbits(B)*r.choice((1,-1)); b=r.getrandbits(B)*r.choice((1,-1))
        m+= fondi(a,b,da,db,1<<62,60)[0]>0
    return B,da,db,n,m

import math
def distanza(arg):  # random z with |parts|<2^B; d of length about L in a random direction
    seed,B,n,L=arg; r=random.Random(seed); m=0
    for _ in range(n):
        a=r.getrandbits(B)*r.choice((1,-1)); b=r.getrandbits(B)*r.choice((1,-1))
        while True:
            t=r.random()*2*math.pi; da,db=round(L*math.cos(t)),round(L*math.sin(t))
            if da or db: break
        m+= fondi(a,b,da,db,1<<62,60)[0]>0
    return L,n,m
def direzione(arg):  # proportion of mergings with z+1 against the angle from the nearest axis that is a multiple of 45 degrees
    seed,B,n=arg; r=random.Random(seed); out=[]
    for _ in range(n):
        a=r.getrandbits(B); b=r.getrandbits(B); t=math.degrees(math.atan2(b,a))%45
        out.append((min(t,45-t), fondi(a,b,1,0,1<<62,60)[0]>0))
    return out
