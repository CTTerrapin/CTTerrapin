// S(590,576,3), no singleton, at least 293 parts. See the section on long partitions.
// Compile with g++ -O3 -std=c++17 -ffp-contract=off length.cpp -o length
// Run ./length 293 585 1 1 for the entire range.
// The four integers are the first length, last length, length stride,
// and stride for the number of twos (use 1 for a complete check).
// Standard output lists residual pairs (length, number of twos).
// Standard error gives length, states, groups, residuals and CPU seconds.
// A residual pair needs the separate branch calculation.
#include <algorithm>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <limits>
#include <stdexcept>
using namespace std;
using I=int64_t;
constexpr I scale=I(1)<<34;
constexpr int N=1170;
static_assert(numeric_limits<double>::is_iec559&&numeric_limits<double>::digits==53);
double C[586][586],inv[586][586];
I dp[2][391][300],row[1171],maxima[2][1171];
long long states=0,groups=0,failed=0;
// Upper concave hull in increasing order of excess t.
struct Hull{
 int last=-1,x[300];
 I y[300];
 void insert(int t,I v){
    while(last>=1 && (y[last]-v)*(x[last]-x[last-1]) <= (y[last-1]-y[last])*(t-x[last])) --last;
    ++last;x[last]=t;y[last]=v;
 }
};
// The deletion types have multiplicities p and q. Spend a weighted
// distance t moving left from both right endpoints. The next segment
// is whichever gives the greater gain per unit distance. Round up.
I mixture(const Hull &a,const Hull &b,int p,int q,int t) {
 int i=p?a.last:0,k=q?b.last:0;
 const int n=p+q;
 if(!t)return (p*a.y[i]+q*b.y[k]+n-1)/n;
 for(;;){
    if(i&&(!k||(a.y[i-1]-a.y[i])*(b.x[k]-b.x[k-1])>=(b.y[k-1]-b.y[k])*(a.x[i]-a.x[i-1]))){
       int w=a.x[i]-a.x[i-1];
       if(p*w>=t) return ((p*w-t)*a.y[i]+t*a.y[i-1]+q*w*b.y[k]+n*w-1)/(n*w);
       t-=p*w;--i;
    }else{
       int w=b.x[k]-b.x[k-1];
       if(q*w>=t)return ((q*w-t)*b.y[k]+t*b.y[k-1]+p*w*a.y[i]+n*w-1)/(n*w);
       t-=q*w;--k;
    }
 }
}
// Expected contribution when interleaving z twos with the other labels.
I score(int L,int z,int j,int s,bool middle){
 int m=L-z;
 const double A=1.+(z+m/3.)/L;
 double sum=0;
 for(int w:{577,591})for(int i=max(0,(w+1-s)/2); i<=z&&2*i+s<=w+2;++i){
    int l=i+j;
    if(!l||l==L)continue;
    double p=C[m][j]*C[z][i]*inv[L][l];
    double u=1.+(i+j/3.)/l,v=1.+(z-i+(m-j)/3.)/(L-l);
    sum+=p*u*v/A;
 }
 return I((sum*(middle?.5:1.)+1e-9)*scale)+1;
}
bool check(int L,int z){
 ++groups;
 // B is excess over 3 per non-two label.
 int m=L-z,T=N-2*z,B=T-3*m,h=m;
 double low=1+(z+m*m/double(max(1,T-m)))/L;
 const I cap=I((2.+4.*z/(L-1)*(1.-2./(L*low))-1e-8)*scale);
 const I credit=I((3./(L-1)*(1.-1.5/(L*low))-2.*(1.+z/(L-1.))/(3.*L)-1e-9)*scale);
 int start=max(0,(577-2*z-B+2)/3);
 for(int j=start; j<=h; j++){
    auto &dest=dp[j&1],&prev=dp[1-(j&1)];
    int a=3*j,b=a+B;
    int lo=max(577-2*z,a),hi=min(593,b);
    fill(row+a,row+b+1,0);
    for(int s=lo;s<=hi;s++)row[s]=score(L,z,j,s,false);
    if(j==m)fill(maxima[j&1]+a,maxima[j&1]+b+1,-1000*scale);
    // The prefix has e even and o odd non-two labels. The excess
    // over the parity-specific minima 4 and 3 is 2t.
    for(int e=0;e<=min(j,B);++e){
       int o=j-e,W=(B-e)/2;
       Hull x,y;
       states+=W+1;
       for(int t=0;t<=W;++t){
          int s=a+e+2*t;
          I v=row[s];
          if(j>start&&j>0){
             x.insert(t,o?prev[e][t]:0);
             y.insert(t,e?prev[e-1][t]:0);
             v+=mixture(x,y,o,e,t);
          }
          dest[e][t]=v;
          if(j==m&&(j>0||!t)){
             // At least o-t of the odd labels have size three.
             I &val=maxima[j&1][s];
             val=max(val,v-credit*max(0,o-t));
          }
       }
    }
 }
 return maxima[m&1][T]<cap;
}
int main(int argc,char**argv){
 if(argc!=5)return 2;
 if(fegetround()!=FE_TONEAREST)throw runtime_error("Use round-to-nearest");
 for(int i=0;i<586;i++){
    C[i][0]=C[i][i]=1;
    for(int j=1;j<i;++j)C[i][j]=C[i-1][j-1]+C[i-1][j];
    for(int j=0;j<=i;++j)inv[i][j]=1/C[i][j];
 }
 int l0=atoi(argv[1]),l1=atoi(argv[2]),step=atoi(argv[3]),zs=atoi(argv[4]);
 if(l0<293||l0>l1||l1>585||step<1||step>585||zs<1||zs>585)return 2;
 for(int L=l0;L<=l1;L+=step){
    auto st=clock(); states=groups=failed=0;
    for(int z=max(0,3*L-N);z<=L;z+=zs){
       if(z==L&&2*z!=N)continue;
       if(!check(L,z)){++failed;cout<<L<<" "<<z<<"\n";}
    }
    cout.flush();
    cerr<<L<<" "<<states<<" "<<groups<<" "<<failed<<" time "<<(clock()-st)/double(CLOCKS_PER_SEC)<<"\n";
 }
}
