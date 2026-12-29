// Coefficients without singletons. See the proof for the partition of
// the domain. This is the final stage after length.cpp and parity_bound.cpp.
// Each invocation takes Lmin Lmax test_limit min_twos max_twos min_threes
// max_threes (inclusive). The driver obtains these ranges by computation.
#include <algorithm>
#include <cfenv>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <vector>
using namespace std;
using I=int64_t;
const I Q=I(1)<<34;
const int N=1170;
static_assert(numeric_limits<double>::is_iec559 && numeric_limits<double>::digits==53);
double C[600][600],iv[600][600];
I removed;
int L,tw,tr,lo2,hi2,lo3,hi3;
// Number of labels, weight, reciprocal sum and number of choices.
struct Entry{int a,s;double w,f;};
using G=vector<Entry>;
G v[600],tmp;
long long nodes,steps,groups,cuts,lim,hard,attempt;
int pref[600];

I ceildiv(I a,int b){return (a+b-1)/b;}

struct Hull{
 int last=-1,x[595];
 I y[595];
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
// Optional refinement for d=5. Write each residual part as 5+2u or
// 6+2u. Index the deletion table by prefix length j, even count e and
// total u. At j=1, the predecessor excess can only be zero.
I weights[300][1190];
I vals[2][295][590];
bool parity(int m,int E,I limit){
    for(int j=0;j<=m;j++){
       for(int e=0;e<=min(j,E);e++){
        int o=j-e;
        Hull a,b;
        for(int t=0;t<=(E-e)/2;t++){
           I val=weights[j][e+2*t];
           if(j>0){
             a.insert(t,o?vals[1-j%2][e][t]:0);
             b.insert(t,e?vals[1-j%2][e-1][t]:0);
             val+=mixture(a,b,o,e,t);
           }
           vals[j%2][e][t]=val;
        }
       }
    }
    for(int e=E%2;e<=min(m,E);e+=2)if(vals[m%2][e][(E-e)/2]>=limit)return false;
    return true;
}
// Fix the labels described by g. The other m have weight T, and
// belong to D + step * Z_{>=0}. W is the fixed reciprocal sum.
// At D=3 the unassigned threes are charged to their positive terms.
bool test(const G& g,int D,int m,int T,double W,int step=1,bool par=false){
    nodes++;
    if(nodes>lim)abort();
    int E=T-D*m;
    if(E<0||(!m&&T)||E%step)return true;
    E/=step;
    double hi=W+m/max(3.,D-1.), A=1+hi/L, low=1+(W+(double)(m*m)/max(1,T-m))/L;
    double cap=2*(1+2.*tw/(L-1)*(1-2/(L*low))+1.5*tr/(L-1)*(1-1.5/(L*low)));
    I limit=I((cap-1e-7)*Q);
    static I dp[2][1200];
    static double row[1200];
    int hull[1200];
    // For a reflection pair use the shorter-prefix side, with half
    // weight on equality. The parity variant uses the entire order.
    int mid=par?m:(m+1)/2;
    int start=max(0,(577-(N-T)-E*step+D-1)/D);
    if(par){ if(m>234||D!=5||step!=1)abort(); start=0; }
    if(start>mid)return true;
    if(start>0)fill_n(dp[(start-1)%2],E+1,0LL);
    for(int h=start;h<=mid;h++){
        int a=h*D;
        I *cur=dp[h%2],*prev=dp[1-h%2];
        int b=h?E:0;
        fill_n(row,b+1,0.);
        if((par||2*h<=m)&&a<=593&&a+b*step+N-T>=577){
            double w0=h/max(3.,D-1.),p0=C[m][h]/A;
            int gs=577-a-b*step, ge=593-a;
            int l=lower_bound(g.begin(),g.end(),gs,[](const Entry&e,int x){return e.s<x;})-g.begin();
            int stop=upper_bound(g.begin()+l,g.end(),ge,[](int x,const Entry& e){return x<e.s;})-g.begin();
            if(stop-l>1000000)abort();
            for(int z=l;z<stop;z++){
                auto e=g[z];
                int j=e.a+h;if(!j||j==L)continue;
                double p=e.f*p0*iv[L][j];
                double y=p*(1+(e.w+w0)/j)*(1+(hi-e.w-w0)/(L-j));
                for(int w:{577-a-e.s,591-a-e.s}){
                    if(w+2<0||w>b*step)continue;
                    for(int i=max(0,(w+step-1)/step);i<=min(b,(w+2)/step);i++)row[i]+=y;
                }
            }
        }
        steps+=b+1;
        if(par){
            for(int x=0;x<=b;x++)weights[h][x]=I(row[x]*Q)+1;
            continue;
        }
        auto score=[&](int x){return I(row[x]*(2*h==m?Q/2:Q))+1;};
        if(!h){cur[0]=score(0);continue;}
        if(h==1){for(int x=0;x<=b;x++)cur[x]=prev[0]+score(x);continue;}
        // The previous prefix has mean excess (h-1)x/h. Evaluate
        // the upper concave hull of previous[0..x] at that point.
        int size=1,pos=0; hull[0]=0;
        cur[0]=prev[0]+score(0);
        for(int x=1;x<=b;x++){
            while(size>=2){
                int y=hull[size-1],z=hull[size-2];
                if((prev[y]-prev[z])*(x-y)>(prev[x]-prev[y])*(y-z))break;
                size--;
            }
            hull[size++]=x;
            int w=(h-1)*x;
            pos=min(pos,size-2);
            while(pos&&hull[pos]*h>w)pos--;
            while(hull[pos+1]*h<w)pos++;
            int l=hull[pos],q=hull[pos+1];
            cur[x]=score(x)+ceildiv(prev[l]*(q*h-w)+prev[q]*(w-l*h),(q-l)*h);
        }
    }
    if(par)return parity(m,E,limit);
    if(!m)return 2*dp[0][0]<limit;
    if(m==1)return dp[0][0]+dp[1][E]<limit;
    for(int i=0;i<=E;i++)if(dp[mid%2][i]+dp[(m-mid)%2][E-i]>=limit)return false;
    return true;
}
// Extend the fixed-label profiles; discard unreachable weights and
// tiny events. A charge for all discarded events is in the proof.
void append(G& out,const G& in,int d,int t,int m,int T){
    out.clear();
    const int lo=577-T;
    int F=L-m;
    for(auto e:in){
        int first=max(0,(lo-e.s+d-1)/d),last=min(t,(593-e.s)/d);
        for(int i=first;i<=last;i++){
            double w=e.f*C[t][i];int a=e.a+i;
            if(w<1e-28*C[F][a]){if(++removed>1000000000000LL)abort();continue;}
            out.push_back({a,e.s+d*i,e.w+i/(d-1.),w});
        }
    }
    if(out.size()>1000000)abort();
    groups+=out.size();
    sort(out.begin(),out.end(),[](const Entry&a,const Entry&b){return a.s<b.s;});
}
// The all-multiples case is tested directly for base 2. For base 5
// all known parts are then multiples of five and no target is. For
// base 7 the remaining total is required to be nonzero modulo seven.
bool skip(int d,int m,int T,double W,int base){
    if(m<2)return false;
    const G& g=v[d-1];
    if(base==2){
        if(!test(g,d+(d%2),m,T,W,2))return false;
    }else if(base!=5&&base!=7)return false;
    attempt++;
    for(int x=d; x<=T-(m-1)*d;x++){
        if(x%base==0)continue;
        append(tmp,g,x,1,m-1,T-x);
        if(!test(tmp,d,m-1,T-x,W+1./(x-1))){
            return false;
        }
    }
    cuts++;return true;
}
// Fix the largest remaining nonmultiple whose single-label test
// failed. A repeated copy of that same value is still a candidate.
// If depth is exhausted, return to ordinary enumeration.
bool exceptions(const G& g, int m, int T, double W, int base, const vector<int>& candidates, int dep) {
    if(T%base==0 && !test(g,base*2,m,T,W,base))return false;
    if(dep>7)return false;
    G sub;
    vector<int> bad;
    for(int x:candidates){
        if(x>T-(m-1)*2*base)break;
        if(m==1&&T!=x)continue;
        append(sub,g,x,1,m-1,T-x);
        if(!test(sub,2*base,m-1,T-x,W+1./(x-1)))bad.push_back(x);
    }
    while(!bad.empty()){
        int x=bad.back();
        append(sub,g,x,1,m-1,T-x);
        if(!exceptions(sub,m-1,T-x,W+1./(x-1),base,bad,dep+1))return false;
        bad.pop_back();
    }
    return true;
}
void rec(int d,int m,int T,double W){
    if(nodes>lim)abort();
    if(d>=3&&test(v[d-1],d,m,T,W))return;
    if(m==0||d>=594){
        cerr<<"UNRESOLVED "<<L<<" ";for(int i=2;i<d;i++)if(pref[i])cerr<<i<<"^"<<pref[i]<<" ";cerr<<endl;hard++;
        return;
    }
    if(tw==0&&tr==0&&L>=133&&L<=228&&(d==10||d==14)&&pref[d/2]*2>L){
        vector<int> candidates;
        for(int x=d+1;x<=T-(m-1)*d;x++)if(x%(d/2))candidates.push_back(x);
        if(exceptions(v[d-1],m,T,W,d/2,candidates,0)){cuts++;return;}
    }
    if(d>=8&&T%7!=0&&d<=23&&pref[7]*2>L&&tw==0&&tr==0&&pref[4]==0&&pref[5]==0&&pref[6]==0&&skip(d,m,T,W,7))return;
    if(d>=6&&d<=11&&pref[5]*2>L&&tw==0&&tr==0&&pref[4]==0&&
       (d<=7||accumulate(pref+6,pref+min(10,d),0)==0) && (d<=6||pref[6]==0) && skip(d,m,T,W,5))return;
    if(hi3==0&&d==5&&tr==0&&tw>0&&test(v[4],5,m,T,W,1,true)){cuts++;return;}
    if(d>=5&&d%2==1&&tr==0&&pref[4]*3>=L){
        bool even=true;for(int i=5;i<d;i+=2)if(pref[i])even=false;
        if(even&&skip(d,m,T,W,2))return;
    }

    // The other m-t parts will be at least d+1. A successful test
    // with minimum still 3 covers all larger counts of threes.
    for(int t=max(0,(d+1)*m-T);t<=m;t++){
        if(nodes>lim)abort();
        if(t==m&&T!=m*d)continue;
        if(d==2&&(t<lo2||t>hi2))continue;
        if(d==3&&(t<lo3||t>hi3))continue;
        if(d==2){tw=t;tr=0;}
        if(d==3)tr=t;
        pref[d]=t;
        append(v[d],v[d-1],d,t,m-t,T-t*d);
        if(d==3&&t>=1&&(t<=3||t%5==0)&&test(v[d],d,m-t,T-t*d,W+t/(d-1.))){tr=0;break;}
        rec(d+1,m-t,T-t*d,W+t/(d-1.));
        if(d==2)tw=0;
        if(d==3)tr=0;
    }
    pref[d]=0;
}
int main(int argc,char**argv){
    if(argc!=8||fegetround()!=FE_TONEAREST)return 2;
    int first=atoi(argv[1]),last=atoi(argv[2]);
    lim=atoll(argv[3]);
    lo2=atoi(argv[4]); hi2=atoi(argv[5]);
    lo3=atoi(argv[6]); hi3=atoi(argv[7]);
    if(first<2||last>390||first>last||lo2<0||lo2>hi2||lo3<0||lo3>hi3)return 2;
    for(int i=0;i<600;i++){
        C[i][0]=C[i][i]=1;
        for(int j=1;j<i;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];
        for(int j=0;j<=i;j++)iv[i][j]=1/C[i][j];
    }
    v[1].push_back({0,0,0,1});
    for(L=first;L<=last;L++){
        nodes=steps=groups=hard=attempt=cuts=removed=0;
        rec(2,L,N,0);
        cout<<L<<" "<<lo2<<" "<<hi2<<" "<<lo3<<" "<<hi3<<" "<<nodes
            <<" "<<groups<<" "<<steps<<" "<<cuts<<" "<<hard<<endl;
        if(hard)return 1;
    }
}
