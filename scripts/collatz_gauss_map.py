# Collatz-type map on the Gaussian integers, with real and imaginary parts tied together
from collections import Counter
UNITA = [(1, 0), (0, 1), (-1, 0), (0, -1)]
def pari(z): return (z[0] + z[1]) % 2 == 0          # divisible by 1+i
def dividi(z): a, b = z; return (a + b) // 2, (b - a) // 2   # z/(1+i)
def tre_volte(z):
    for _ in range(3):
        if not pari(z): return False
        z = dividi(z)
    return True
def unita(z):  # the only u with 3z+u divisible by (1+i)^3
    return next(u for u in UNITA if tre_volte((3*z[0]+u[0], 3*z[1]+u[1])))
def giro(z):   # from an odd point to the next odd point
    u = unita(z); z = (3*z[0]+u[0], 3*z[1]+u[1])
    while pari(z): z = dividi(z)
    return z
if __name__ == "__main__":
    R, fine = 150, {}
    for a in range(-R, R + 1):
        for b in range(-R, R + 1):
            if (a + b) % 2 == 0: continue
            z, via = (a, b), []; visti = set()
            while z not in fine and z not in visti: visti.add(z); via.append(z); z = giro(z)
            if z in fine: e = fine[z]
            else: e = min(via[via.index(z):], key=lambda w: (w[0]**2 + w[1]**2, w))
            for w in via: fine[w] = e
    print("cycles reached:", Counter(fine[a, b] for a in range(-R, R+1) for b in range(-R, R+1) if (a+b) % 2))
