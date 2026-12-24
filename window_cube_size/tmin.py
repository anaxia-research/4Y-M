# For the zero-flux window criterion (Thm yi:thm:global): smallest cube T with delta_sigma(T;b) <= c/2,
# c = 1/4160 < x_c, so the target is sup X^0(T;.) <= c - delta_sigma(T;b) >= c/2.  Exact rationals + mpmath.
from mpmath import mp, mpf, log
mp.dps=40
c=mpf(1)/4160
def eps(T,b):
    a=mpf(3)/2*b
    return 144*b**2*T**3*a**(T-2)*(1+a)**2/(1-a)**3
def delta(T,b):
    e=eps(T,b); return None if e>=mpf(8)/7 else -log(1-mpf(7)/8*e)
print(" b         alpha    T_min   delta(T_min)   bound needed on X^0   cube size (sites T^4)")
for b in ['0.47388','0.5','0.55','0.6','0.62','0.64','0.65','0.66','0.665','0.666','0.6666']:
    b=mpf(b);T=4
    while True:
        d=delta(T,b)
        if d is not None and d<=c/2: break
        T+=1
    print(f" {float(b):<9} {float(1.5*b):.5f}  {T:6d}   {float(d):.3e}      X^0 <= {float(c-d):.3e}      {T**4:.2e}")
