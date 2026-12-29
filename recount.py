"""A second calculation of the integer certificate via exact rational arithmetic.

See source/ChenNumeric.lean and source/ChenSignal.lean for the analytic inequalities.
This calculation alone does not certify the analytic number theory.
"""
from fractions import Fraction as Q
from math import factorial
D, K = Q(52,25), Q(31,20)
T=D+1
C=T+1/K
def charge(x):
    # The formal certificate rounds strictly up, even at integer boundaries.
    return (10_000_000*x.numerator)//x.denominator + 1
def penalty(i):
    s=Q(1496-i,1)/Q(2701,10)
    if s<=T:
        p=C/s
    else:
        x=K*(s-T)
        p=1+1/(K*T*sum(x**j/factorial(j) for j in range(4)))
    return charge(p*Q(10001,10000*i))
def switched(i):
    return charge(Q(10001,10000)*Q(3,i*(1996-i))*(Q(1000-i,2)+Q(1,10000)))
def certificate():
    P=sum(penalty(i) for i in range(270,1000))
    H=sum(switched(i) for i in range(270,1000))
    print("730 slices, integer penalty and switching charges:",P,H)
    assert P<=15_910_000 and H<=5_750_000
    u=K*(Q(554,100)-D)
    assert sum(u**j/factorial(j) for j in range(10))>=200
    S=2*(1-Q(5,1000))-Q(1591,1000)
    J=Q(1002,1000)*Q(2701,10000)*C/Q(1496,1000)
    M=S-Q(575,1000)*J
    print("score lower bound:",S,"switch multiplier:",J)
    print("certified remaining margin:",M,"=",float(M))
    print("additional slack after reserving 1/100:",M-Q(1,100))
    assert M>=Q(1,100)
if __name__=="__main__":certificate()

