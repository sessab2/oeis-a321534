// Exhaustive threshold verifier for 19 nonattacking rooks.
// clang++ -std=c++17 -O3 -march=native independent19.cpp -o independent19
// ./independent19 81   or   ./independent19 80
#include <array>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <numeric>
#include <set>
#include <cassert>

namespace {
constexpr int N=19,L=N-1;
using Board=std::array<int,N>;
using Bits=unsigned __int128;
using Word=uint32_t;
constexpr Word FULL=(Word(1)<<N)-1;
constexpr int groups[][8]={{13,16,17,18},{13,15,16,17,18},{11,13,16,17,18},{11,13,15,16,17,18}};
constexpr int K=sizeof groups/sizeof *groups;
static_assert(K==4);
Bits support[K];
int allowance[K];
struct Edge{Bits label; Word charges;};
Edge edge[N][N];
int depthOrder[2*N],x[N],y[N];
Board board;
int cutoff;
unsigned long long expanded[N+1]={};
std::set<Board> solutions;
int size(Bits b){return __builtin_popcountll(b)+__builtin_popcountll(b>>64);}
int reflectDistance(int a){return std::min(a,L-a);}
void setup(){
  // Create directions by taking all positive multiples of primitive pairs.
  int id=0;
  for (int a=1;a<N;a++) for(int b=a;b<N;b++) if(std::gcd(a,b)==1){
    Bits one=Bits(1)<<id++;
    for(int r=1;r*b<N;r++) edge[r*a][r*b].label=edge[r*b][r*a].label=one;
  }
  assert(id==102);
  // Each finished column-pair or row-pair with a gap in H costs
  // one unit. Any new direction touching H repays one unit. Since
  // 2*min(H)>18, each repayment coincides with at least one charge.
  // No future step can reduce the spent balance.
  for (int s=0;s<K;s++){
    bool member[N]={};
    int totalCharges=0;
    for(int q:groups[s])if(q){
      assert(2*q>L);
      totalCharges+=2*(N-q);
      member[q]=true;
    }
    for(int a=1;a<N;a++) for(int b=1;b<N;b++){
      int count=member[a]+member[b];
      edge[a][b].charges|=Word(count)<<(8*s);
      if(count && std::gcd(a,b)==1) support[s]|=edge[a][b].label;
    }
    allowance[s]=totalCharges+id-size(support[s])-cutoff;
    fprintf(stderr,"test %d: %d directions, %d incidences, allowance %d\n",s,size(support[s]),totalCharges,allowance[s]);
    assert(totalCharges<256);
  }
  // Deterministic order of lines. Skip both occupied rows and occupied columns.
  int pos=0;
  for(int k=0;k<=L/2;k++)for(int j=0;j<2;j++){
    int axis=((j+k)&1)*N;
    depthOrder[pos++]=axis+k;
    if(k!=L-k)depthOrder[pos++]=axis+L-k;
  }
  assert(pos==2*N);
}
std::set<Board> allImages(const Board& a){
  std::set<Board> result;
  for(int i=0;i<8;i++){
    Board p;
    for(int j=0;j<N;j++){
      int u=(i&1)?L-j:j;
      int v=(i&2)?L-a[j]:a[j];
      if(i&4)p[v]=u;else p[u]=v;
    }
    result.insert(p);
  }
  return result;
}
bool allowed(Bits represented, Word charges){
  for(int s=0;s<K;s++){
    int used=(charges>>(8*s))&255;
    if(used>allowance[s]+size(represented&support[s]))return false;
  }
  return true;
}
void dfs(int at,int count,Word columns,Word rows,Bits represented,Word charges){
  ++expanded[count];
  if(count==N){
    if(size(represented)>=cutoff)solutions.insert(*allImages(board).begin());
    return;
  }
  int line;
  do line=depthOrder[at++];while(((line<N?columns:rows)>>(line%N))&1);
  Word candidates=FULL^(line<N?rows:columns);
  while(candidates){
    int i=__builtin_ctz(candidates);
    candidates^=Word(1)<<i;
    int u=(line<N?line:i),v=(line<N?i:line-N);
    // Orient an edge rook nearest its edge midpoint onto the left
    // edge at height <=9. Ties need not have unique orientations.
    if(!count){if(v>9)continue;}
    else{
      if((u==L && reflectDistance(v)>board[0]) ||
         ((v==0||v==L) && reflectDistance(u)>board[0]))continue;
    }
    Word nextCharges=charges;
    Bits next=represented;
    for(int j=0;j<count;j++){
      const Edge &e=edge[std::abs(u-x[j])][std::abs(v-y[j])];
      next|=e.label;
      nextCharges+=e.charges;
    }
    if(!allowed(next,nextCharges))continue;
    x[count]=u;y[count]=board[u]=v;
    dfs(at,count+1,columns|(1<<u),rows|(1<<v),next,nextCharges);
    if(!count) fprintf(stderr,"finished %d in %.2fs\n",v,double(clock())/CLOCKS_PER_SEC);
  }
}
}
int main(int argc,char**argv){
  cutoff=argc==2?atoi(argv[1]):81;
  if(cutoff<80 || cutoff>102)return 1;
  setup();
  dfs(0,0,0,0,0,0);
  int total=0;
  for(const Board &p:solutions){
    int cardinality=allImages(p).size();total+=cardinality;
    for(int a:p)printf("%d ",a+1);
    printf("| %d\n",cardinality);
  }
  printf("n=19 threshold=%d placements=%d orbits=%zu\n",cutoff,total,solutions.size());
  for(int i=0;i<=N;i++)fprintf(stderr,"%d %llu\n",i,expanded[i]);
}
