from fractions import Fraction as Fr
import sympy as sp
data=[0,8,66,288,900,2280,4998,9856,17928,30600,49610,77088,115596,168168,238350,330240,448528,598536,786258,1018400,1302420,1646568,2059926,2552448,3135000,3819400,4618458,5546016,6616988,7847400]
def brute(n):  # sum over a x b rectangles (a+b=n) of sum_{i<j} |r_i-r_j|^2 over its 2n boundary lattice points
    tot=0
    for a in range(1,n):
        b=n-a
        pts=[(x,y) for x in range(a+1) for y in range(b+1) if x in (0,a) or y in (0,b)]
        assert len(pts)==2*n
        tot+=sum((p[0]-q[0])**2+(p[1]-q[1])**2 for i,p in enumerate(pts) for q in pts[:i])
    return tot
print([brute(n) for n in range(1,31)]==data)
n,a=sp.symbols('n a',integer=True,positive=True)
X=lambda a,b: a**2*(b-1)/2+a*(a+1)*(a+2)/6
S=sp.factor(sp.summation(4*n*X(a,n-a),(a,1,n-1)))
print(S, sp.expand(S-n**2*(n-1)*(n**2+2)/3)==0)
x=sp.symbols('x'); g=2*x**2*(1+x)**2*(4+x)/(1-x)**6
print(sp.series(g,x,0,31).removeO().as_poly(x).all_coeffs()[::-1][1:]==data)
print([brute(n) for n in range(1,70)]==[n*n*(n-1)*(n*n+2)//3 for n in range(1,70)])
