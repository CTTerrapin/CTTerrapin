// HNF search for periodic porous exponential domination on two plane lattices.
// Build: g++ -O3 -std=c++17 -fopenmp HNF.cpp -o hnf
// Run:   OMP_NUM_THREADS=4 ./hnf 6
// Arguments are largest k, optionally smallest k (default 1).
// Team size changes elapsed time only. Omit -fopenmp to run serially.
#include <algorithm>
#include <climits>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <tuple>
#include <vector>
using namespace std;

constexpr int MAXK=6, MAXN=34*MAXK, R=24;
using Score=uint32_t;
constexpr Score one=Score(1)<<R;
static_assert(34ull*one+16ull*(R+2)+MAXK <= UINT32_MAX);
struct Grid {
    int sides;  // 8 in the king graph, 6 in the triangular graph
    int target() const { return sides==8?27:21; }
    int mass() const { return 2+4*sides; }
    Score tail() const { return 2*sides*(R+2); }
    int radius(int x,int y) const {
        int d=max(abs(x),abs(y));
        return sides==8?d:max(d,abs(x-y));
    }
    // Rotations and one reflection. Opposite matrices have the same
    // action on sublattices and on the standard, centrally symmetric solution.
    pair<int,int> transform(int x,int y,int j) const {
        if(j&1) swap(x,y);
        for(int i=0;i<j/2;i++) {
            int z=(sides==8?-y:x-y);
            y=x; x=z;
        }
        return {x,y};
    }
    int sym() const {return sides==8?4:6;}
};
int mod(int x,int m) {return (x%m+m)%m;}
struct Period {
    int a,b,c; // columns (a,0), (b,c)
    int n() const {return a*c;}
    int idx(int x,int y) const {
        int ry=mod(y,c);
        return a*ry+mod(x-((y-ry)/c)*b,a);
    }
    Period image(Grid g,int j) const {
        auto [x0,y0]=g.transform(a,0,j);
        auto [x1,y1]=g.transform(b,c,j);
        int v=gcd(y0,y1), u=n()/v;
        // A vector (w,v) belongs to the transformed lattice iff its
        // determinants with both transformed basis vectors are multiples of n.
        for(int w=0;w<u;w++)
            if((w*y0-v*x0)%n()==0 && (w*y1-v*x1)%n()==0)
                return {u,w,v};
        abort();
    }
    bool operator<(Period p) const {return tie(a,b,c)<tie(p.a,p.b,p.c);}
};
struct Stats {
    uint64_t nodes=0, tests=0, lattice=0, stripes=0, other=0, unresolved=0;
    Stats& operator+=(Stats s) {
        nodes+=s.nodes; tests+=s.tests; lattice+=s.lattice; stripes+=s.stripes;
        other+=s.other; unresolved+=s.unresolved;
        return *this;
    }
};

constexpr int W = (MAXN+63)/64;
struct Mask {
    uint64_t block[W]={};
    void set(int i){block[i>>6]|=1ULL<<(i&63);}
    bool empty() const { uint64_t x=0;for(auto b:block)x|=b;return !x; }
    int first() const { for(int i=0;i<W;i++)if(block[i])return 64*i+__builtin_ctzll(block[i]);return -1; }
    Mask minus(Mask b) const {Mask res;for(int i=0;i<W;i++)res.block[i]=block[i]&~b.block[i];return res;}
    void keep(Mask b){for(int i=0;i<W;i++)block[i]&=b.block[i];}
};
struct Search {
    Grid g;
    Period p;
    int n,k;
    Score w[MAXN][MAXN], sums[MAXK+1][MAXN];
    Mask near[MAXN], possible[MAXN];
    bool taken[MAXN];
    int selected[MAXK];
    Stats stats;
    bool standard() const {
        if(n!=g.target()*k) return false;
        for(int j=0;j<g.sym();j++) {
            auto good=[&](int x,int y){
                auto [u,v]=g.transform(x,y,j);
                return (u+(g.sides==8?5:8)*v)%g.target()==0;
            };
            if(!good(p.a,0)||!good(p.b,p.c))continue;
            int i=0;
            for(;i<k;i++) if(!good(selected[i]%p.a,selected[i]/p.a))break;
            if(i==k)return true;
        }
        return false;
    }
    bool striped() const {
        // Check both orientations. The row containing the origin is occupied.
        if(g.sides!=8||n!=27*k)return false;
        for(int j=0;j<2;j++) {
            Period q=p.image(g,j);
            if(q.a%9 || q.c%6)continue;
            bool present[MAXN]={};
            for(int i=0;i<k;i++) {
                auto [x,y]=g.transform(selected[i]%p.a,selected[i]/p.a,j);
                present[q.idx(x,y)]=true;
            }
            bool ok=true;
            int previous=-1;
            // Include one extra row to check the seam (the twist q.b).
            for(int y=0;y<=q.c;y+=6) {
                int t=0;
                while(t<9 && !(present[q.idx(t,y)]&&present[q.idx(t+4,y)]))t++;
                if(t==9) {ok=false;break;}
                for(int x=0;x<q.a;x++)
                    if(present[q.idx(x,y)]!=(mod(x-t,9)==0||mod(x-t,9)==4))ok=false;
                if(previous!=-1 && mod(t-previous,9)!=2 && mod(t-previous,9)!=7)ok=false;
                previous=t;
            }
            // The tested rows already contain q.a*q.c/27=k points.
            if(ok)return true;
        }
        return false;
    }
    void classify(bool uncertain) {
        if(uncertain)stats.unresolved++;
        else if(standard()) {stats.lattice++;return;}
        else if(striped()) {stats.stripes++;return;}
        else stats.other++;
        #pragma omp critical
        {
            cerr<<(uncertain?"UNRESOLVED":"EXCEPTION")<<" sides="<<g.sides<<" k="<<k
                <<" N="<<n<<" HNF="<<p.a<<","<<p.b<<","<<p.c<<" centers=";
            for(int j=0;j<k;j++)cerr<<" ("<<selected[j]%p.a<<","<<selected[j]/p.a<<")";
            cerr<<endl;
        }
    }
    // Test a completed choice. Base contains either k-1 or k-2 centers.
    template <bool pair>
    void test(const Score* base,int h,int j=0) {
        stats.tests++;
        bool uncertain=false;
        for(int v=0;v<n;v++) {
            Score value=base[v]+w[h][v]+(pair?w[j][v]:0);
            if(value+g.tail()<one)return;
            if(value<one)uncertain=true;
        }
        classify(uncertain);
    }
    bool late(int d) {
        const Score* s=sums[d];
        int r=k-d;
        // Each site of deficit > r*1/4 must be covered by a
        // center contributing more than 1/4.
        const Score cutoff=one/4;
        if(r!=2&&r!=3)return false;
        // near[v] is the set of h with w[v][h]>one/4.
        // possible[v] is the union of near[h] over h in near[v].
        Mask low;
        int v=-1;
        for(int i=0;i<n;i++)if(s[i]<one-g.tail()-r*cutoff){v=i;low.set(i);}
        if(v<0)return false;
        Mask A=near[v];
        int old[MAXN],q=0;
        for(int j=0;j<W;j++)for(uint64_t w0=A.block[j];w0;w0&=w0-1) {
            int h=j*64+__builtin_ctzll(w0);
            if(taken[h])continue;
            taken[h]=true;old[q++]=h;
            selected[d]=h;
            if(r==3){
                for(int i=0;i<n;i++)sums[d+1][i]=s[i]+w[h][i];
                visit(d+1);
                continue;
            }
            Mask rem=low.minus(near[h]);
            int u=rem.first();
            if(u>=0&&!rem.minus(possible[u]).empty())continue;
            Mask B;
            if(u<0){
                for(int i=0;i<n;i++)B.set(i);
            } else {
                B=near[u];
                for(;;) {
                    int t=rem.first();
                    if(t<0||B.empty())break;
                    B.keep(near[t]);
                    rem.block[t>>6]&=rem.block[t>>6]-1;
                }
            }
            for(int b=0;b<W;b++)for(uint64_t bits=B.block[b];bits;bits&=bits-1) {
                int j0=b*64+__builtin_ctzll(bits);
                if(taken[j0])continue;
                selected[d+1]=j0;
                test<true>(s,h,j0);
            }
        }
        for(int i=0;i<q;i++)taken[old[i]]=false;
        return true;
    }
    void visit(int d) {
        if(d<0||d>=k||d>=MAXK)abort();
        stats.nodes++;
        if(late(d))return;
        Score* s=sums[d];
        int r=k-d;
        // A site with least current weight must receive among the remaining
        // centers at least one contribution >= its outstanding deficit / r.
        int v=int(min_element(s,s+n)-s);
        Score threshold=(s[v]+g.tail()>=one)?0:(one-g.tail()-s[v]+r-1)/r;

        int used[MAXN], q=0;
        for(int h=0;h<n;h++) {
            if(taken[h]||w[v][h]<threshold)continue;
            selected[d]=h;
            if(r==1) {
                test<false>(s,h);
            } else {
                // Partition completions by the first admissible h in them.
                // Earlier admissible h stay forbidden until this call returns.
                taken[h]=true; used[q++]=h;
                for(int i=0;i<n;i++)sums[d+1][i]=s[i]+w[h][i];
                visit(d+1);
            }
        }
        for(int i=0;i<q;i++)taken[used[i]]=false;
    }
    Stats run(Grid gg,Period pp,int kk) {
        g=gg;p=pp;n=p.n();k=kk;
        stats={}; fill(taken,taken+n,false);
        Score row[MAXN]={};
        for(int y=-R;y<=R;y++)for(int x=-R;x<=R;x++){
            int d=g.radius(x,y);
            if(d<=R) row[p.idx(x,y)]+=Score(1)<<(R+1-d);
        }
        for(int u=0;u<n;u++)for(int v=0;v<n;v++)
            w[u][v]=row[p.idx(u%p.a-v%p.a,u/p.a-v/p.a)];
        for(int v=0;v<n;v++){
            near[v]=Mask{};
            possible[v]=Mask{};
            for(int h=0;h<n;h++)
                if(w[v][h]>one/4)near[v].set(h);
        }
        for(int v=0;v<n;v++)for(int h=0;h<n;h++)
            if(w[v][h]>one/4)
               for(int j=0;j<W;j++)possible[v].block[j]|=near[h].block[j];
        if(k==1) {
            // Translation places the unique center at the origin.
            fill(taken+1,taken+n,true);
            fill(sums[0],sums[0]+n,Score(0));
            visit(0);
        }
        else {
            taken[0]=true;selected[0]=0;
            copy(row,row+n,sums[1]);
            visit(1);
        }
        return stats;
    }
};
// The king row argument. If f(r) bounds the count within horizontal
// radius r, sum the nested intervals against the truncated kernel.
template <class F>
int layers(int h,F f) {
    int total=f(14);
    for(int r=h;r<=14;r++)total+=f(r)*(1<<(14-r));
    return total;
}

// Upper bounds at scale 2^14 for a row with five consecutive
// vacancies and for a row with two consecutive gaps of size five.
void gap_check() {
    auto simple=[](int r){
        int length=2*r+1;
        return 2*(length/9)+min(length%9,2);
    };
    auto interval=[](int span){
        return 1+2*(span/9)+(span%9>=4);
    };
    auto general=[&](int r){return interval(2*r);};
    auto middle=[&](int r){return r<5?1:1+2*interval(r-5);};
    auto two=[&](int r){return r==5?2:general(r);};
    auto fewer=[&](int r){return r==3?1:general(r);};
    const int tail=16*(14+2);
    int hole=layers(3,simple)+2*(layers(6,simple)+layers(12,simple))+tail;
    int double5=layers(3,middle)+max(layers(3,two),layers(3,fewer))
        +2*layers(9,general)+tail;
    cout<<"gap upper "<<hole<<" "<<double5;
    if(max(hole,double5)>=(1<<14))abort();
}

// Once each row has residues 0,4 up to translation, use scale 2^12.
int weight(int height,int x) {
    int total=0;
    for(int dx=-12;dx<=12;dx++) {
        int d=max(abs(dx),height),r=mod(x+dx,9);
        if(d<=12 && (r==0||r==4))total+=1<<(13-d);
    }
    return total;
}
int extreme(int height,bool biggest) {
    int m=biggest?0:INT_MAX;
    for(int x=0;x<9;x++) {
        int w=weight(height,x);
        m=biggest?max(m,w):min(m,w);
    }
    return m;
}
void row_check() {
    gap_check();
    cout<<"\nstep upper";
    for(int s:{0,1,3,4}) {
        int x=s==3?8:s==4?4:0;
        int v=weight(3,x)+weight(3,x-s)+2*extreme(9,true)+224;
        cout<<" "<<v;
        if(v>=4096)abort();
    }
    cout<<"\nheight lower";
    for(int y=0;y<=3;y++) {
        int m=INT_MAX;
        for(int x=0;x<9;x++) {
            int v=weight(y,x)+extreme(12-y,false);
            for(int h:{6-y,6+y})v+=min(weight(h,x-2),weight(h,x+2));
            m=min(m,v);
        }
        cout<<" "<<m;
        if(m<4096)abort();
    }
    cout<<endl;
}
int main(int argc,char** argv) {
    int last=argc>1?atoi(argv[1]):6, first=argc>2?atoi(argv[2]):1;
    if(first<1||last>MAXK||first>last) return 2;
    row_check();
    cout<<"graph k periods orbits nodes tests lattice striped other unresolved"<<endl;
    for(int k=first;k<=last;k++)for(int sides:{8,6}) {
        Grid g{sides}; vector<Period> tt; int tot=0;
        for(int n=g.target()*k;n<=g.mass()*k;n++)
            for(int a=1;a<=n;a++)if(n%a==0)
                for(int b=0;b<a;b++) {
                    tot++;
                    Period p{a,b,n/a}; bool rep=true;
                    for(int j=1;j<g.sym();j++)if(p.image(g,j)<p){rep=false;break;}
                    if(rep)tt.push_back(p);
                }
        Stats all;
        #pragma omp parallel
        {
            Search search{};
            Stats local;
            #pragma omp for schedule(dynamic)
            for(int t=0;t<int(tt.size());t++)local+=search.run(g,tt[t],k);
            #pragma omp critical
            all+=local;
        }
        cout<<(sides==8?'K':'S')<<' '<<k<<' '<<tot<<' '<<tt.size()<<' '<<all.nodes<<' '<<all.tests<<' '<<all.lattice<<' '<<all.stripes<<' '<<all.other<<' '<<all.unresolved<<endl;
        if(all.unresolved||all.other)return 1;
    }
}
