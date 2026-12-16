// Independent row-pair calculation for U(4k,k). C++17, GCC or Clang.
// A threshold records the number of blocks choosing the left square in a
// pair of consecutive rows. Two successive thresholds agree on their
// shared row if the interval of blocks between them belongs to the other row.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Number = unsigned __int128;

std::string decimal(Number n) {
    std::string s;
    do { s.push_back('0' + n % 10); n /= 10; } while (n);
    return std::string(s.rbegin(), s.rend());
}

Number count(int k) {
    std::vector<int> word(2*k);
    std::fill(word.begin()+k,word.end(),1);
    std::vector<Number> ways(2*k+1);
    std::array<std::vector<std::pair<int,int>>,2> intervals;
    Number total=0;
    // By reflection in a horizontal axis, double the words starting in 0.
    do {
        for (auto& spans:intervals) spans.clear();
        for (int a=0,b; a<2*k; a=b) {
            b=a+1;
            while (b<2*k && word[b]==word[a]) ++b;
            intervals[word[a]].emplace_back(a,b);
        }
        std::fill(ways.begin(),ways.end(),1);
        // First shared row is even, so vary thresholds along 0-runs.
        for (int row=2; row<4*k; ++row) {
            for (auto [a,b]:intervals[row%2]) {
                Number weight=ways[a];
                for (int j=a+1; j<=b; ++j) {
                    if (__builtin_add_overflow(weight,ways[j],&weight))
                        throw std::overflow_error("threshold");
                }
                std::fill(ways.begin()+a,ways.begin()+b+1,weight);
            }
        }
        for (auto n:ways)
            if (__builtin_add_overflow(total,n,&total))
                throw std::overflow_error("sum");
    } while (std::next_permutation(word.begin()+1,word.end()));
    if (__builtin_add_overflow(total,total,&total))
        throw std::overflow_error("reflection");
    return total;
}

int main(int argc,char** argv) {
    int limit=argc>1?std::atoi(argv[1]):10;
    if (limit<1 || limit>14) return 2;
    for (int k=1;k<=limit;++k)
        std::cout<<k<<" "<<decimal(count(k))<<std::endl;
}
