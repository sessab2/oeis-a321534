// Count bipartite walks directly, using a matrix supplied by the prefixes
// of a balanced word. GCC and Clang support unsigned __int128.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Number = unsigned __int128;
std::string decimal(Number x) {
   if (x<10) return std::to_string(static_cast<int>(x));
   return decimal(x/10)+char('0'+x%10);
}
Number checked(Number x, Number y) {
   Number z;
   if (__builtin_add_overflow(x,y,&z)) throw std::overflow_error("walk count");
   return z;
}
Number walks(int k) {
   std::vector<int> a(k+1), b(k+1);
   std::vector<Number> left(k+1),right(k+1);
   Number total=0;
   // Choose A positions. Swapping A and B reverses start and finish,
   // so by reversal of every walk the total doubles.
   int end=1<<(2*k);
   for (int mask=1;mask<end;mask+=2) {
      if (__builtin_popcount(static_cast<unsigned>(mask))!=k) continue;
      int i=0,j=0;
      a[0]=b[0]=0;
      for (int t=0;t<2*k;++t)
         if ((mask>>t)&1) a[++i]=j;
         else b[++j]=i;
      std::fill(left.begin(),left.end(),1);
      // a[i] is the first allowed j. The last equals a[i+1] or k.
      // b[j] has the transposed meaning.
      for (int step=1;step<4*k;++step) {
         auto& in=step%2?left:right;
         auto& out=step%2?right:left;
         auto& first=step%2?b:a;
         for (int u=0;u<=k;++u) {
            int last=(u==k?k:first[u+1]);
            Number count=in[first[u]];
            for(int v=first[u]+1;v<=last;++v) count=checked(count,in[v]);
            out[u]=count;
         }
      }
      for (auto x:right) total=checked(total,x);
   }
   return checked(total,total);
}
int main(int argc,char**argv) {
    int stop=argc>1?std::atoi(argv[1]):10;
    if (stop<1||stop>14) return 2;
    for (int k=1;k<=stop;k++) std::cout<<k<<" "<<decimal(walks(k))<<std::endl;
}
