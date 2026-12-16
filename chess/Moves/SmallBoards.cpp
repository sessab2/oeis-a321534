// c++ -std=c++17 -O3 SmallBoards.cpp -o small && ./small
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using Mask = std::uint64_t;
struct Line { Mask mask; int length; };
std::vector<Line> lines;
Mask bit(int i){ return Mask(1)<<i; }
int count(Mask m){return __builtin_popcountll(m);}
int best; long long ways;
std::vector<int> order;
int bound(Mask full,Mask empty, const Line& l){
    Mask p=full&l.mask, e=empty&l.mask;
    Mask possible=l.mask&~empty;
    if (!possible) return 0;
    int holes = l.length-count(p);
    Mask before = (possible&-possible)-1;
    Mask after = ~(~Mask(0)>>__builtin_clzll(possible));
    // With at least two pieces there are at most length-2 free
    // squares. One piece has only length-1 destinations.
    int cap=std::max(l.length-1,2*(l.length-2));
    return std::min(cap,2*holes-count(e&(before|after)));
}
void visit(int depth, Mask full,Mask empty){
    int total=0;
    for(auto l:lines)total+=bound(full,empty,l);
    if(total<best)return;
    if(depth==(int)order.size()){
        if(total>best){best=total;ways=0;}
        ++ways;
        return;
    }
    Mask square=bit(order[depth]);
    visit(depth+1,full|square,empty);
    visit(depth+1,full,empty|square);
}
int main(){
    for(int n=1;n<=6;++n)for(int queens=0;queens<=1;++queens){
        order.clear();lines.clear();
        for(int layer=0;layer<=(n-1)/2;++layer){
            for(int i=0;i<n;++i)for(int j=0;j<n;++j)
                if(std::min({i,j,n-1-i,n-1-j})==layer)order.push_back(i*n+j);
        }
        for(int k=0;k<2*n-1;++k)for(int d=0;d<(queens?4:2);++d){
            Mask m=0;
            for(int i=0;i<n;++i)for(int j=0;j<n;++j)
                if((d==0?i+j:d==1?i+n-1-j:d==2?i:j)==k)m|=bit(i*n+j);
            if(count(m)>1)lines.push_back({m,count(m)});
        }
        int q[]={0,0,4,17,40,76,128};
        best=0;ways=0;
        visit(0,0,0);
        std::cout<<(queens?"Queens ":"Bishops ")<<n<<": "<<best<<" moves, "<<ways<<" maximizing placements.\n"<<std::flush;
        if(best!=q[n]/(queens?1:2) || (n==6 && ways!=1))return 1;
    }
}
