// Exhaust the score-summary test for small abstract lengths L = 1,...,12.
// Not a list of all supports. P = poisoned, E = empty, other indices are
// half the score. The L endpoint merges off-orbit and goal cases. The test
// takes the most permissive progress allowed by a clean product. Code q=2
// is the full leaf support. H and K also account for tiny trees.
#include <bits/stdc++.h>
using namespace std;
int L,E; constexpr int P=-1;using ll=long long;
int d(int x){return x==P?-1000:x==E?2*L+1:2*x;}
ll a(int x){return x==P?0:1ll<<x;}
struct S{
int D,l,r,q,H;ll K;
S(int D,int l,int r,int q):D(D),l(l),r(r),q(q){
 int u=d(D),s=min(d(l),d(r)+1);
 ll A=a(D),B=min(a(l),a(r));
 H=(q==1)+max({q==2?0:r==P?1:2,3+u,4+s,4+u+s});
 K=max({q==2?1ll:r==P?2ll:4ll,8*A*A,16*B*B});
}
void print(){cerr<<D<<" "<<l<<" "<<r<<" "<<q<<" h>= "<<H<<" k>= "<<K<<endl;}
};
int mx(int x,int y){return x==E||y==E?E:x!=y||x==P?P:min(L,x+1);}
int main(){
for(L=1;L<=12;L++){
 E=L+1;vector<S> v;
 for(int i=-1;i<=E;i++)for(int j=-1;j<=E;j++)for(int k=-1;k<=E;k++)for(int q=0;q<2;q++) v.emplace_back(i,j,k,q);
 v.emplace_back(P,P,P,2); long long total=0,quad=0,singular=0,mid=0;
 for(auto x:v)for(auto y:v){
 int l=min(x.q==1?E:y.D,y.q==1?E:x.D),r=min(x.q?y.D:E,y.q?x.D:E);
 int D=min({x.r==E||y.r==E?E:P, (x.l==E||y.l==E||(x.l==L&&y.l==L))?E:0,mx(x.l,y.r),mx(x.r,y.l)});
 S z(D,l,r,0);
 total++;quad+=(D!=P&&l!=P&&r!=P);singular+=(D==E&&l==E&&r==E);mid+=(l!=E&&r!=E);
 if(z.H>1+max(x.H,y.H)||z.K>x.K+y.K){x.print();y.print();z.print();return 1;}
 }
 cout<<"L="<<L<<" total="<<total<<" all-clean="<<quad<<" to-singleton="<<singular<<" both-sides="<<mid<<" ok"<<endl;
}
}
