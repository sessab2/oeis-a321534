// Direct branch and bound on every subset of n^2 cells. No structural assumptions.
// c++ -std=c++17 -O3 rook_search.cpp -o rook_search && ./rook_search
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
int n, best, boundLine[2187], pw[8], rows[7], cols[7];
long long ways, classes;
bool canonical(){
    // Each of the eight bijections is a rotation or a reflection.
    uint64_t images[8] = {};
    for(int i=0; i<n; ++i) for(int j=0; j<n; ++j) {
        if(rows[i]/pw[j]%3 != 2) continue;
        for(int b=0; b<8; ++b){
            int x=i,y=j;
            if(b&1) swap(x,y);
            if(b&2) x=n-1-x;
            if(b&4) y=n-1-y;
            images[b] |= uint64_t(1) << (x*n+y);
        }
    }
    return *min_element(images,images+8) == images[0];
}
vector<pair<int,int>> cells;

int lineValue(int w){
    int value = 0;
    for (int i=0; i<n; ++i) if(w>>i&1) {
        for(int d : {-1,1}){
            for(int j=i+d; j>=0 && j<n && !(w>>j&1); j+=d) ++value;
        }
    }
    return value;
}

void search(int step, int upper) {
    if (upper < best) return;
    if (step == n*n) {
        if(upper > best) { best=upper; ways=0; classes=0; }
        ++ways; classes+=canonical();
        return;
    }
    auto [i,j] = cells[step];
    int oldr=rows[i], oldc=cols[j];
    int remaining=upper-boundLine[oldr]-boundLine[oldc];
    for(int state : {2,1}){
        rows[i]=oldr+state*pw[j]; cols[j]=oldc+state*pw[i];
        search(step+1,remaining+boundLine[rows[i]]+boundLine[cols[j]]);
    }
    rows[i]=oldr; cols[j]=oldc;
}

int main(){
    pw[0]=1; for(int i=1; i<=7; ++i) pw[i]=3*pw[i-1];
    for(n=1; n<=7; ++n){
        // Digit 0 = undecided, 1 = empty, 2 = occupied. Try every whole line
        // to find the true largest score extending each ternary pattern.
        fill(boundLine,boundLine+pw[n],0);
        for(int w=0; w<1<<n; ++w){
            int s=lineValue(w);
            for(int known=0; known<1<<n; ++known){
                int code=0;
                for(int j=0; j<n; ++j)
                    if(known>>j&1) code+=pw[j]*(1+((w>>j)&1));
                boundLine[code]=max(s,boundLine[code]);
            }
        }
        best=0; ways=0; classes=0; cells.clear();
        for(int i=0; i<n; ++i) for(int j=0; j<n; ++j) cells.emplace_back(i,j);
        auto rank=[](pair<int,int> c){
            int i=min(c.first,n-1-c.first), j=min(c.second,n-1-c.second);
            return 10*max(i,j)+min(i,j);
        };
        stable_sort(cells.begin(),cells.end(),[&](auto u,auto v){return rank(u)<rank(v);});
        search(0,2*n*boundLine[0]);
        cout<<n<<" "<<best<<" "<<ways<<" "<<classes<<endl;
    }
}
