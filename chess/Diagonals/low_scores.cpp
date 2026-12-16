// Fixed-cutoff search for every score up to seven, with no symmetry pruning.
// c++ -std=c++17 -O3 low_scores.cpp -o low_scores
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <utility>

using namespace std;

int n, rows[30], frequencies[30][30], counts[8];
bool occupied[30];

pair<int, int> gap(int i, int j) {
    int a = i-j, b = abs(rows[i]-rows[j]);
    if (a>b) swap(a,b);
    int g = gcd(a,b);
    return {a/g,b/g};
}

void extend(int i, int score) {
    if (i == n) {
        ++counts[score];
        return;
    }
    for (int y=0; y<n; ++y) {
        if (occupied[y]) continue;
        rows[i]=y;
        int t=score, j=0;
        while (j<i && t<=7) {
            auto [a,b] = gap(i,j++);
            if (frequencies[a][b]++ == 0) ++t;
        }
        if (t<=7) {
            occupied[y]=true;
            extend(i+1,t);
            occupied[y]=false;
        }
        while (j>0) {
            auto [a,b] = gap(i,--j);
            --frequencies[a][b];
        }
    }
}

int main() {
    cout << "n,n1,n2,n3,n4,n5,n6,n7\n";
    for (n=2; n<=29; ++n) {
        fill(counts,counts+8,0);
        extend(0,0);
        cout << n;
        for (int i=1;i<=7;++i) cout << ',' << counts[i];
        cout << endl;
    }
}
