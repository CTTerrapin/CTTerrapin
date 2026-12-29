// Partial checker for S(590,576,3), no 1's or 3's, length at most 292.
// Build: g++ -O3 -std=c++17 -ffp-contract=off parity_bound.cpp -o parity_bound
// Run:   ./parity_bound 2 292 0 291 > unresolved.txt
// Stdout lists exactly the pairs (length, #twos) needing further work.
// See the accompanying mathematical description for the two bounds.
#include <cassert>
#include <cfenv>
#include <algorithm>
#include <cmath>
#include <cstdint>

#include <cstdlib>
#include <iostream>
#include <limits>
using namespace std;
using I=int64_t;
static_assert(numeric_limits<double>::is_iec559 && numeric_limits<double>::digits==53);
constexpr int N=1170, MAX=294, T=588;
constexpr I S=I(1)<<30;
constexpr double adjust=1.+0x1p-37; // outward inflation before rounding
double C[MAX][MAX], invC[MAX][MAX];
void init(){
 for(int i=0;i<MAX;i++){
  C[i][0]=C[i][i]=1;
  for(int j=1;j<i;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];
  for(int j=0;j<=i;j++)invC[i][j]=1/C[i][j];
 }
}

// A concave majorant with an increasing sequence of abscissas.
struct Hull{
 int n=0; I a[T]; int x[T];
 void add(int u,I y){
  while(n>1 && (a[n-1]-a[n-2])*(u-x[n-1]) <= (y-a[n-1])*(x[n-1]-x[n-2]))--n;
  assert(n<T);a[n]=y; x[n]=u; ++n;
 }
};
// Advance left from the two right endpoints by a weighted distance t.
// Consume the segment with smaller slope first, bounding the final
// fractional contribution by rounding up, then normalize by o+e.
inline I mix(const Hull& a,const Hull& b,int o,int e,int t){
 int i=a.n-1,j=b.n-1;
 assert(i>=0 && j>=0);
 if(o==0)i=0;
 if(e==0)j=0;
 I sum=o*a.a[i]+e*b.a[j];
 while(t>0){
  bool left=i&&(!j||(a.a[i]-a.a[i-1])*(b.x[j]-b.x[j-1])
                  <=(b.a[j]-b.a[j-1])*(a.x[i]-a.x[i-1]));
  assert(left?i>0:j>0);
  const Hull& h=left?a:b;
  int &z=left?i:j, count=left?o:e;
  int dx=h.x[z]-h.x[z-1];
  I dy=h.a[z]-h.a[z-1];
  if(t<=count*dx){
   I v=t*dy; sum-=v/dx-(v%dx<0); break;
  }
  t-=count*dx; sum-=count*dy; --z;
 }
 return (sum+o+e-1)/(o+e);
}
I dp[2][MAX][T],g[MAX][N+2]; // outward integer bounds
long long grids=0;
struct Instance{
 static constexpr int D=4;
 int L,x,m,s,ex;
 I cap;
 Instance(int len,int twos): L(len),x(twos),m(L-x),s(2*x),ex(N-s-D*m){}
 void prepare(){
  // Lower bound for twice the normalized positive contribution.
  const I c=N-s-m,b=(L+x)*c+m*m;
  const I num=2*((L-1)*b+2*x*(b-2*c));
  assert(num>0 && num<=I(1500000000));
  cap=S*num/((L-1)*b);
  for(int h=0;h<=m;h++){
   int start=max(0,577-D*h-s),end=min(ex,593-D*h);
   fill_n(g[h],ex+1,0);
   if(!h)end=min(end,0);
   if(h==m)start=max(start,ex);
   for(int k=start;k<=end;k++){
    double row=0;
    for(int t:{577,591}){
     int d=t-D*h-k;
     if(d< -2||d>2*x)continue;
     for(int i=max(0,(d+1)/2);i<=min(x,(d+2)/2);++i){
      int p=i+h;if(!p||p==L)continue;
      int r=L-p;
      // Marks are 2 on all twos and bounded above by 4/3 elsewhere.
      I u=I(L)*(4*p+2*i)*(4*r+2*(x-i));
      I v=I(3)*p*r*(4*L+2*x);
      row+=C[x][i]*C[m][h]*invC[L][p]*u/v;
     }
    }
    assert(row>=0. && row<9.);
    g[h][k]=I(ceil(row*S*adjust));
   }
  }
 }
 // Fix q unknown labels of parity opposite D. Their minimum is D+1.
 // With arbitrary internal orders of each group, the excess divided by 2
 // is coordinatewise nondecreasing in the prefix counts (i,j).
 bool grid(int q)const{
  ++grids; int e=m-q,rest=(ex-q)/2;
  double prob[MAX][MAX];
  for(int i=0;i<=q;i++)for(int j=0;j<=e;j++)
   prob[i][j]=C[q][i]*C[e][j]*invC[m][i+j]*adjust;
  I total=0,f[MAX];
  for(int z=0;z<=rest;z++){
   f[e]=0;
   int lower=e;
   for(int i=0;i<=q;i++){
    // A row of differences has zero support outside the following
    // interval. Both endpoints of the interval decrease with i. The
    // updated array f[j] is constant to the left of the interval.
    int a=(D+1)*i+2*z;
    if(a>595)break;
    int lo=max(0,(577-s-a+D-1)/D),hi=min(e,(595-a)/D);
    if(lo>hi)continue;
    I row=0,best=hi==e?0:f[max(hi+1,lower)],edge=f[lower];
    for(int j=hi;j>=lo;j--){
     I value=I(ceil(prob[i][j]*g[i+j][i+2*z]));
     if(z)value-=I(ceil(prob[i][j]*g[i+j][i+2*z-2]));
     row+=value;
     best=max(best,(j<=lower?edge:f[j])+row);
     f[j]=best;
    }
    lower=lo;

   }
   total+=f[lower];
   if(total>=cap)return false;
  }
  return true;
 }
 bool prove(){
  assert(m>0 && ex>=0 && (ex%2)==0 && ex/2<T);
  prepare();
  if(m==1)return g[0][0]+g[1][ex]<cap;
  const int mid=(m+1)/2;
  for(int h=0;h<=mid;h++){
   int limit=min(h,ex);
   for(int o=0;o<=limit;o++){
    int e=h-o;
    Hull a,b;
    I* cur=dp[h&1][o];
    int last=h?(ex-o)/2:0;
    // Scores vanish until the first feasible prefix.
    int first=h?min(last+1,max(0,(577-s-D*h-o+1)/2)):0;
    fill_n(cur,first,0);
    if(first>last)continue;

    if(first){
     a.add(0,0);b.add(0,0);
     if(first>1){a.add(first-1,0);b.add(first-1,0);}
    }
    for(int t=first;t<=last;t++){
     I val=g[h][o+2*t];
     if(2*h==m)val=(val+1)/2;
     if(2*h>m)val=0;
     if(h==1)val+=dp[0][0][0];
     if(h>1){
      a.add(t,o?dp[(h-1)&1][o-1][t]:0);
      b.add(t,e?dp[(h-1)&1][o][t]:0);
      val+=mix(a,b,o,e,t);
     }
     dp[h&1][o][t]=val;
    }
   }
  }
  for(int q=ex%2;q<=min(m,ex);q+=2){
   int rest=(ex-q)/2;
   I avg=0;
   for(int o=max(0,q-(m-mid));o<=min(mid,q);o++){
    I best=0;
    for(int t=0;t<=rest;t++)best=max(best,dp[mid&1][o][t]+dp[(m-mid)&1][q-o][rest-t]);
    avg+=I(ceil(best*C[q][o]*C[m-q][mid-o]*invC[m][mid]*adjust));
   }
   if(avg>=cap&&!grid(q))return false;
  }
  return true;
 }
};
int main(int argc,char**argv){
 if(argc!=5)return 2;
 assert(fegetround()==FE_TONEAREST);
 int start=atoi(argv[1]),end=atoi(argv[2]),first=atoi(argv[3]),last=atoi(argv[4]);
 if(start<2||end>292||start>end||first<0||first>last||last>291)return 2;
 init();
 int count=0,fail=0;
 for(int L=start;L<=end;L++){
  for(int x=first;x<=min(last,L-1);x++){
   count++;
   if(!Instance(L,x).prove()){cout<<L<<' '<<x<<'\n';++fail;}
  }
  cout.flush();
  if(L%10==0||L==end)
   cerr<<"Through length "<<L<<", pairs "<<count<<", grid calls "<<grids
       <<", unresolved "<<fail<<endl;
 }
}
