// Singletons in the elementary expansion of S(590,576,3).
// C++17, no floating point, no precomputed cases.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using I = int64_t;
constexpr int N = 1169, Max = N/2;
constexpr I S = I(1)<<30;
I ceildiv(I a, I b) { return (a+b-1)/b; }

// Upper bound a * 2^e / S, with S <= a < 2S. Every operation rounds up.
struct Bound { I a=S; int e=0; };
Bound ratio(Bound x, int p, int q) {
    I a=x.a*p, b=q;
    while(a<S*b) { a*=2; --x.e; }
    while(a>=(2*S-1)*b) { b*=2; ++x.e; }
    return {ceildiv(a,b),x.e};
}
Bound multiply(Bound x, Bound y) {
    I a=x.a*y.a; int e=x.e+y.e;
    if(a>(2*S-1)*S) return {ceildiv(a,2*S),e+1};
    return {ceildiv(a,S),e};
}
Bound choose[Max+1][Max+1], inverse[Max+1][Max+1];
void initialize() {
    for(int n=1;n<=Max;++n) for(int j=1;j<=n;++j) {
        choose[n][j]=ratio(choose[n][j-1],n-j+1,j);
        inverse[n][j]=ratio(inverse[n][j-1],j,n-j+1);
    }
}
I units(Bound x) {
    if(x.e>2) abort();
    if(x.e>=0) return x.a<<x.e;
    if(x.e<=-31) return 1;
    return 1+((x.a-1)>>(-x.e));
}

struct Profile { int len, sum; Bound count; };
using Profiles=vector<Profile>;
Profiles extend(const Profiles& old, int d, int c) {
    Profiles out=old;
    for(const auto& u:old) for(int i=1;i<=c && u.sum+i*d<=592;++i)
        out.push_back({u.len+i,u.sum+i*d,multiply(u.count,choose[c][i])});
    if(out.size()>10000000) abort();
    return out;
}
int L;
I visited=0, trials=0, removed=0, leaves=0;
int cnt[N+1];

// Prefix probability upper bound. m unspecified parts are at least d;
// their sum is N-s, leaving b units above the common minimum d.
bool certify(const Profiles& profiles, int d, int m, int s, I cap) {
    ++trials;
    const int b=N-s-d*m, mid=(m+1)/2;
    if(b<0 || b>N || (!m && b)) abort();
    I dp[2][N+1],row[N+1]; int stack[N+1];
    for(int h=0;h<=mid;++h) {
        I *cur=dp[h%2], *prev=dp[1-h%2];
        const int end=h?b:0, start=h*d;
        fill(row,row+end+1,0);
        // For odd m the final row is used only to reconstruct one
        // conditional mean. For even m the central cut is shared equally.
        if(2*h<=m && start<=592 && start+end+s>=577) {
            for(const auto& u:profiles) {
                int pos=u.sum+start;
                if(pos>592 || pos+end<577) continue;
                int j=u.len+h;
                if(!j || j==L) continue;
                I weight=units(multiply(multiply(u.count,choose[m][h]),inverse[L][j]));
                for(int t : {577,578,591,592}) if(0<=t-pos && t-pos<=end)
                    row[t-pos]+=weight;
            }
            if(2*h==m) for(int v=0;v<=end;++v) row[v]=ceildiv(row[v],2);
        }
        if(!h) { cur[0]=row[0]; continue; }
        int size=0, index=0;
        for(int v=0;v<=end;++v) {
            if(!v || h==1) { cur[v]=row[v]+prev[0]; stack[0]=0; size=1; continue; }
            // Upper concave envelope of prev[0..v] at (h-1)*v/h.
            while(size>=2) {
                int y=stack[size-1], x=stack[size-2];
                if((prev[y]-prev[x])*(v-y)>(prev[v]-prev[y])*(y-x)) break;
                --size;
            }
            stack[size++]=v;
            int w=(h-1)*v;
            index=min(index,size-2);
            while(index && stack[index]*h>w) --index;
            while(stack[index+1]*h<w) ++index;
            int a=stack[index], c=stack[index+1];
            I mean=ceildiv(prev[a]*(c*h-w)+prev[c]*(w-a*h),(c-a)*h);
            cur[v]=row[v]+mean;
        }
        for(int v=0;v<=end;++v) if(cur[v]>(I(1)<<40)) abort();
    }
    int low=m==1?b:0;
    for(int v=low;v<=b;++v)
        if(dp[mid%2][v]+dp[(m-mid)%2][b-v]>cap) return false;
    return true;
}

// Known multiplicities are those below d.  Upper and lower bounds refer
// to the sum of 1/(x-1) over known x >= 4, measured in units of 1/S.
void search(const Profiles& prof, int d, int m, int s, I upper, I lower) {
    ++visited;
    const I z=d>2?cnt[2]:0, t=d>3?cnt[3]:0;
    I U=upper+ceildiv(m*S,max(3,d-1));
    I V=lower+z*S+t*S/2+(m?m*S*m/(N-s-m):0);
    I cap=2*(S-ceildiv(U,L)+(z?z*(V-S)/(L-1)/L:0));
    if(cap>=2*S || certify(prof,d,m,s,cap)) return;
    if(!m || d>592) {
        cerr<<"unresolved length "<<L<<" d="<<d<<" unknown="<<m;
        for(int i=2;i<d;++i) if(cnt[i]) cerr<<' '<<i<<'^'<<cnt[i];
        cerr<<'\n'; ++leaves; return;
    }
    // Optional shortcut. If the known parts are all 5, at least one
    // remaining part x is not divisible by 5 since 5 does not divide N.
    if(d==10 && cnt[5]==L-m && cnt[5]>100) {
        bool ok=true;
        for(int x=d;x<=N-s-(m-1)*d;++x) if(x%5 && (m>1 || s+x==N)) {
            if(!certify(extend(prof,x,1),d,m-1,s+x,cap)) {ok=false; break;}
        }
        if(ok) {++removed; return;}
    }
    for(int c=max(0,s+(d+1)*m-N);c<=m;++c) {
        if(c==m && s+c*d!=N) continue;
        cnt[d]=c;
        I p=d>=4?c*S:0;
        if(c) search(extend(prof,d,c),d+1,m-c,s+c*d,upper+ceildiv(p,d-1),lower+p/(d-1));
        else search(prof,d+1,m,s,upper,lower);
    }
}

int main(int argc, char** argv) {
    initialize();
    int first=argc>1?atoi(argv[1]):1, last=argc>2?atoi(argv[2]):Max;
    if(first<1 || first>last || last>Max) return 2;
    for(L=first;L<=last;++L) {
        I before=visited, tests=trials, shortcuts=removed;
        search({{0,0,{}}},2,L,0,0,0);
        cout<<L<<" "<<visited-before<<" "<<trials-tests<<" "<<removed-shortcuts<<endl;
    }
    cout<<"lengths "<<first<<".."<<last<<" nodes "<<visited
        <<" tests "<<trials<<" shortcuts "<<removed<<" unresolved "<<leaves<<endl;
    return leaves?1:0;
}
