"""Finite checks of the n=3..7 witness and 40,000 extra products per n.
Run with Python 3.10+ without -O. Prints n, L, N, products, distinct scored
supports, final height and log2 of the leaf count. No exhaustive search.
"""
if not __debug__:
 raise RuntimeError("Run without optimization to retain assertions")
from functools import cache
from random import Random
from itertools import product
rng=Random(312123)
for n in range(3,8):
 L=n*(2**n-1);m=6*n+2;N=3*m+2
 # local 0,1 none; 2,3 idle; 4 carry; 5 poison.
 z=6*n;P=[6*i+5 for i in range(n)]+[z+1]
 C=[6*i+(2 if i==n-1 else 0) for i in range(n)]+[z];G=[x+(x!=z) for x in C]
 def op(x,y):
  i,j=x//6,y//6
  if i==j:
   if i==n:return z if x==y==z else z+1
   return z if x==y and x not in P else P[i]
  if n in (i,j):return z
  if j==(i+1)%n:x,y=y,x;i,j=j,i
  if i!=(j+1)%n:return z
  if x in P or y in P:return P[i]
  b=x%2; u=y%6
  if u<=1:return 6*i+b
  if u<=3 and i>0:return 6*i+2+b
  return 6*i+(4 if b else 3)
 def bits(S):return sum(1<<x for x in set(S))
 def each(s):
  while s: yield (s&-s).bit_length()-1;s&=s-1
 orbit={};X=bits(C)
 for step in range(L+1):
  assert X not in orbit and (X==bits(G))==(step==L)
  orbit[X]=step
  X=bits(op(x,y) for x,y in product(each(X),repeat=2))
 def f(x,y):
  if x>y:x,y=y,x
  if x<=1:return y+m*(1+x) if 2<=y<m+2 else 0
  u,b=divmod(x-2,m);v,c=divmod(y-2,m)
  if u==0:return 0
  if u==v==1:
   if b in G and c in G:return 0
   t=b if b in G else c if c in G else min(b,c)
   return 2+C[t//6]
  if u!=v:return 2+op(b,c)
  return 2+P[b//6] if b//6==c//6 else 0
 mat=[[1<<f(x,y) for y in range(N)] for x in range(N)]
 @cache
 def merge(x,y):
  r=0;I=list(each(y))
  for i in each(x):
   for j in I:r|=mat[i][j]
  return r
 def fiber(x,t):return (x>>(2+t*m))&((1<<m)-1)
 @cache
 def rank(x):
  if x==0:return 2*L+1,2**(L+1)
  if x&bits(P):return -1000000,0
  r=next((i for c,i in orbit.items() if x&c==c),L)
  return 2*r,2**r
 @cache
 def bounds(x):
  (d,A),(l,B),(r,C2)=[rank(fiber(x,t)) for t in range(3)]
  s=min(l,r+1); Y=min(B,C2)
  return max(0,3+d,4+s,4+d+s)+((x&3)==2), max(1,8*A*A,16*Y*Y)
 touched=0
 def prod(a,b):
  global touched
  x,h,k=a;y,H,K=b
  v=merge(x,y);hh=1+max(h,H);kk=k+K;touched+=1
  assert hh>=bounds(v)[0] and kk>=bounds(v)[1]
  return (v,hh,kk)
 def w(a):
  x,h,k=a;return ((x&~3)|((x&1)<<1)|((x&2)>>1),h+1,k)
 def pp(a):return prod(a,a)
 def qq(a):return pp(w(a))
 a=((1<<N)-1,0,1);U=[a]
 for j in range(3):a=pp(a);U.append(a)
 l=pp(a);r=qq(a);U.extend([l,r])
 for j in range(2*L):
  l,r=prod(l,r),prod(w(l),w(r));U.extend([l,r])
 assert pp(pp(l))==(1,4*L+6,2**(2*L+6))
 U.extend([pp(l),pp(pp(l))])
 for i in range(40000):
  s,t=rng.choice(U),rng.choice(U)
  if rng.random()<.25:s=w(s)
  if rng.random()<.25:t=w(t)
  if rng.random()<.25:t=s
  a=prod(s,t);U.append(a)
 print(n,L,N,touched,bounds.cache_info().currsize,pp(pp(l))[1],2*L+6,flush=True)
