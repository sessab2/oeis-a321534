// Arithmetic bounds for NearDiagonal.tex. Build with C++17.
// Every test is integer arithmetic. No board pruning or search is involved.
#include <algorithm>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using Int = long long;
constexpr int N = 1 << 18;
constexpr int H = 3072;
int savings[N+1], within[N+1], between[H+1];

// Positive divisors of a^2 in ascending order.
vector<Int> divisors(int a) {
    vector<Int> v{1};
    for (int p=2; p<=a; ++p) {
        if (Int(p)*p>a) p=a; // The remaining factor is prime.
        if (a%p) continue;
        const int size = int(v.size());
        Int power = 1;
        while (a%p==0) {
            a /= p;
            for (int j=0; j<2; ++j) {
                power *= p;
                for (int i=0; i<size; ++i) v.push_back(power*v[i]);
            }
        }
    }
    sort(v.begin(),v.end());
    return v;
}

// Mark the first order at which each successive saving or loss is possible.
void single_jump() {
    for (int a=1; a<=N; ++a) {
        int k=0;
        for (Int t : divisors(a)) {
            if (t<=a) continue;
            ++k;
            if (2*t<=N) savings[2*t] = max(savings[2*t],k);
            // Odd jump a, or even jump 2a with all numerators doubled.
            Int n = 1 + (a%2 ? (t+a)/2 : t+a);
            if (n<=N) within[n] = max(within[n],k);
        }
    }
    for (int n=1; n<=N; ++n) {
        savings[n] = max(savings[n],savings[n-1]);
        within[n] = max(within[n],within[n-1]);
    }
}

// Reciprocal collisions uv=de between different jumps.
// For each u only multiples of u/gcd(d,u) can serve as e.
void two_jumps() {
    for (int d=2; d<H; ++d) {
        vector<vector<int>> first(d);
        for (int u=d%2 ? 1 : 2; u<=2*(H-1)-d; u+=2) {
            if (u==d) continue;
            int step = u/gcd(d,u);
            for (int e=step; e<d; e+=step) {
                int v = d*e/u;
                if (v%2!=e%2) continue;
                int n = 1+max({d,(d+u)/2,(e+v)/2});
                if (n>H) continue;
                int A = d/gcd(d,e);
                if ((u-d)%(2*A)==0) continue;
                first[e].push_back(n);
            }
        }
        for (int e=1; e<d; ++e) {
            sort(first[e].begin(),first[e].end());
            int k=0;
            for (int n : first[e]) between[n] = max(between[n],++k);
        }
    }
    for (int n=1; n<=H; ++n) between[n] = max(between[n],between[n-1]);
}

void require(bool ok, int n, const char* branch) {
    if (!ok) {
        cerr << "Failed at n = " << n << " in " << branch << "\n";
        throw runtime_error("Unproved inequality");
    }
}

// Explicit loss on the entire possible numerator sets for each pair d>e.
void small_pairs(int n, int target) {
    require(n<=136,n,"small-pair range");
    const int l=n/16;
    for (int d=2; d<n; ++d) {
        for (int e=1; e<d; ++e) {
            int A = d/gcd(d,e);
            int bound = (n-l+1)/2 + (n-(n+A-1)/A-l+3)/2;
            if (bound-2*within[n]-between[n]>=target) continue;
            vector<pair<int,int>> labels;
            for (int r : {e,d}) {
                for (int u=r%2; u<=2*(n-1)-r; u+=2) {
                    if (u==r || (r==d && (u-d)%(2*A)==0)) continue;
                    int g = gcd(r,u);
                    labels.emplace_back(min(u,r)/g,max(u,r)/g);
                }
            }
            sort(labels.begin(),labels.end());
            bound -= int(labels.end()-unique(labels.begin(),labels.end()));
            require(bound>=target,n,"two jumps, explicit labels");
        }
    }
}

int main() {
    single_jump();
    two_jumps();
    int root=1;
    for (int n=32; n<=N; ++n) {
        const int m=n/2, l=n/16, S=within[n], target=m-savings[n];
        while (root*root<n) ++root;
        if (l>=3) {
            int T = n<=H ? between[n] : 9*root;
            int bound = (n-l+1)/2 + (m-l+1)/2 - 2*S - T;
            if (bound<target) small_pairs(n,target);
        }
        int w=(m+4)/3;
        require((n-1+w)/2+2-l-S>=target,n,"overlapping strips");

        // Larger M give M/6-2 > S-savings[n] immediately.
        int stop = min(m,6*(S-savings[n]+3));
        for (int M=1; M<=stop; ++M) {
            int d=n-M;
            int W=min(S,int(2LL*(M-1)*(M-1)/(n+M-2)));
            int K=max(M/2,(2*M+2)/3-2);
            if (K+(d+1)/2-W>=target) continue;
            require(n<=70,n,"small-offset range");
            W=0;
            for (int h=1; h<M; ++h) W += (2*h*h%(d+2*h)==0);
            require(K+(d+1)/2-W>=target,n,"disjoint strips");
        }
    }
    cout << "All three arithmetic bounds passed for 32 <= n <= " << N << ".\n";
}
