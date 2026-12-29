/*
  Negative-coefficient sieve for three-legged spiders, sorted a >= b >= c >= 3.
  Build (GCC, GMP and its C++ headers):
    g++ -std=c++17 -O3 -fopenmp certify.cpp -lgmpxx -lgmp -o certify
    OMP_NUM_THREADS=4 ./certify
  OpenMP is optional. Omit -fopenmp for a serial build.
  No input tables, floating-point operations or external data are used.
*/
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <gmpxx.h>

namespace {
constexpr int MAX_N = 1170;
constexpr int HALF = MAX_N / 2;
using Nat = mpz_class;
using Triple = std::array<int,3>;
struct Pair { int b, c; };
using List = std::vector<Pair>;
struct Row {
    std::array<long long,5> counts{};
    std::vector<Triple> left;
};
Nat choose[HALF+1][HALF+1];

template<class Test> void discard(List &v, Test bad) {
    v.erase(std::remove_if(v.begin(), v.end(), bad), v.end());
}

// If n is a multiple of h, e_h^(n/h) has negative coefficient precisely
// when the interval (b,b+c] has one more multiple of h than (0,c].
void uniform(int n, List &v) {
    for (int h=2; h<=n/2; ++h) if (n%h==0)
        discard(v, [h](Pair p){ return p.b%h+p.c%h >= h; });
}

// Try e_h^x e_k,  h,k >= 2, k != h, n=h*x+k. Divide all terms by
// (h-1)^(x-2), even for x=1. Record each nonempty proper submultiset
// h^i and its complement. Equal weights add, even when h divides k.
// At this bound x*h<=1170 and h,k<=1170, so each term is < 2*1170^3.
// There are at most 1170 terms, well within signed 64-bit arithmetic.
void single_exception(int n, int h, int k, List &v) {
    if (k<2 || k==h || n-k<h) return;
    const int x=(n-k)/h;
    const long long path=1LL*(h-1)*(x*h*(k-1)+k*(h-1));
    std::array<long long,MAX_N+1> W{};
    for (int i=1; i<=x; ++i) {
        const long long prod=1LL*h*((x-i)*h*(k-1)+k*(h-1));
        W[i*h]+=prod;
        W[n-i*h]+=prod;
    }
    for (int i=1; i<n; ++i) W[i]+=W[i-1];
    discard(v, [&](Pair p){ return path+W[p.c]+W[p.b] < W[p.b+p.c]; });
}

// A nonempty path monomial e_h^i e_k^j has coefficient
// Q(i,j)*(h-1)^(i-1)*(k-1)^(j-1). The returned Q is integral even
// when one count is zero. The total number of parts is at most HALF.
Nat Q(int h, int i, int k, int j) {
    if (i==0) return k*(h-1);
    if (j==0) return h*(k-1);
    return choose[i+j-1][j]*(h*(k-1))+choose[i+j-1][i]*(k*(h-1));
}

bool negative(Pair p, int h, int x, int k, int y) {
    // Common positive divisor (h-1)^(x-2)*(k-1)^(y-2).
    Nat value=Q(h,x,k,y)*((h-1)*(k-1));
    for (int d=1; d<=p.c; ++d) {
        for (int base: {0,p.b}) {
            const int s=base+d;
            const int lo=std::max(0,(s-x*h+k-1)/k);
            const int hi=std::min(y,s/k);
            for (int j=lo; j<=hi; ++j) {
                const int i=(s-j*k)/h;
                if (i*h+j*k!=s) continue;
                Nat term=Q(h,i,k,j)*Q(h,x-i,k,y-j);
                if (base==0) value+=term; else value-=term;
            }
        }
    }
    return value<0;
}

void mixed(int n, List &v, int width, int max_y) {
    for (int h=2; h<=width && !v.empty(); ++h)
        for (int k=h+1; k<=h+width && !v.empty(); ++k)
            for (int y=2; y<=max_y && k*y+h<=n && !v.empty(); ++y) {
                const int x=(n-k*y)/h;
                if (h*x+k*y==n)
                    discard(v,[&](Pair p){ return negative(p,h,x,k,y); });
            }
}

Row sieve(int n) {
    List v;
    for (int c=3; 3*c<n; ++c)
        for (int b=c; 2*b+c<n; ++b) v.push_back({b,c});
    Row row;
    row.counts[0]=v.size();
    uniform(n,v);
    row.counts[1]=v.size();
    for (int h=2; h<=n/2 && !v.empty(); ++h) {
        const int r=n%h;
        single_exception(n,h,r,v);
        single_exception(n,h,h+r,v);
    }
    row.counts[2]=v.size();
    mixed(n,v,12,16);
    row.counts[3]=v.size();
    mixed(n,v,24,n);
    row.counts[4]=v.size();
    for (Pair p:v) row.left.push_back({n-1-p.b-p.c,p.b,p.c});
    return row;
}

// Independent final check. Use the path recurrence, not the scaled Q:
// P_0=1, P_s=e_s+sum_{d=2}^s (d-1)e_d P_{s-d}.
// This includes h=1. A path term contains at most one singleton, so
// any product of two paths has zero coefficient when x>=3 and h=1.
Nat direct(int b, int c, int h, int x, int k, int y) {
    if (h==1 && x>=3) return 0;
    std::vector<Nat> z((x+1)*(y+1));
    auto P=[&](int i,int j)->Nat& {return z[i*(y+1)+j];};
    P(0,0)=1;
    for (int i=0;i<=x;++i) for (int j=0;j<=y;++j) {
        if (i+j==1) P(i,j)=1;
        if (i) P(i,j)+=(h-1)*P(i-1,j);
        if (j) P(i,j)+=(k-1)*P(i,j-1);
    }
    Nat value=P(x,y);
    for (int i=0;i<=x;++i) for (int j=0;j<=y;++j) {
        int s=h*i+k*j;
        if (s>=1 && s<=c) value+=P(i,j)*P(x-i,y-j);
        if (s>b && s<=b+c) value-=P(i,j)*P(x-i,y-j);
    }
    return value;
}

void verify_survivor(Triple t) {
    auto [a,b,c]=t;
    int n=a+b+c+1;
    int positive=0,zero=0;
    auto inspect=[&](int h, int x, int k, int y) {
        Nat value=direct(b,c,h,x,k,y);
        if (value<0) throw std::runtime_error("Unexpected negative coefficient");
        if (value>0) ++positive; else ++zero;
    };
    for (int h=1; h<=n; ++h) {
        if (n%h==0) inspect(h,n/h,h+1,0);
        for (int k=h+1; k+h<=n; ++k)
            for (int y=1; k*y+h<=n; ++y)
                if ((n-k*y)%h==0) inspect(h,(n-k*y)/h,k,y);
    }
    std::cout<<"S("<<a<<','<<b<<','<<c<<"): "<<positive<<" positive, "
             <<zero<<" zero, "<<positive+zero<<" total (at most two sizes).\n";
}
} // namespace

int main() {
    for (int n=0;n<=HALF;++n) {
        choose[n][0]=choose[n][n]=1;
        for (int j=1;j<n;++j) choose[n][j]=choose[n-1][j]+choose[n-1][j-1];
    }
    std::vector<Row> rows(MAX_N+1);
    #ifdef _OPENMP
    #pragma omp parallel for schedule(dynamic,1)
    #endif
    for (int n=10;n<=MAX_N;++n) rows[n]=sieve(n);

    std::array<long long,5> counts{};
    std::vector<Triple> survivors;
    for (const auto &row:rows) {
        for (int i=0;i<5;++i) counts[i]+=row.counts[i];
        survivors.insert(survivors.end(),row.left.begin(),row.left.end());
    }
    std::cout<<"Total and remaining after each stage:";
    for (long long count:counts) std::cout<<' '<<count;
    std::cout<<'\n';
    if (survivors!=std::vector<Triple>{{8,5,3},{14,9,5},{590,576,3}})
        throw std::runtime_error("Unexpected survivors");
    for (Triple t:survivors) verify_survivor(t);
}
