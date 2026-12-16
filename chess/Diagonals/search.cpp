// Exhaustive verification of small noncollinear scores.
// c++ -O3 -std=c++17 search.cpp -o search
// ./search [last order, 4 through 29, default 25]
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>

namespace {
int order, cutoff;
int id[32][32], row[32];
bool seen[1024];
long long counts[32];

// Return the predicted best score on two diagonals.
int diagonal_score(int n) {
    const int m = n / 2, step = (n % 2 == 0 ? 2 : 1);
    const int limit = 1 + (m - 1) * step;
    int best = m;
    for (int r = 1; r <= limit; r += step) {
        int loss = 0;
        for (int a = 1; a < r; a += step) {
            if (r * r % a == 0 && r * r / a <= limit) ++loss;
        }
        best = std::min(best, m - loss);
    }
    return best;
}

void visit(unsigned available, int column, int score) {
    if (!available) {
        counts[score] += 2; // Include the omitted horizontal reflection.
        return;
    }
    unsigned choices = available;
    while (choices) {
        const unsigned bit = choices & -choices;
        choices ^= bit;
        const int y = __builtin_ctz(bit);
        // Pick just those permutations whose first two rows increase.
        if (column == 1 && y < row[0]) continue;
        int added[32], len = 0;
        for (int j = column - 1; j >= 0; --j) {
            int d = id[column - j][std::abs(y - row[j])];
            if (!seen[d]) {
                seen[d] = true;
                added[len++] = d;
                if (score + len > cutoff) break;
            }
        }
        if (score + len <= cutoff) {
            row[column] = y;
            visit(available ^ bit, column + 1, score + len);
        }
        while (len > 0) seen[added[--len]] = false;
    }
}
}

int main(int argc, char **argv) {
    int last = argc == 1 ? 25 : std::atoi(argv[1]);
    if (last < 4 || last > 29) return 2;
    std::cout << "n,D(n),D(n+1),min_score,minimizers,n2,n3,n4,n5,n6,n7\n";
    for (order = 4; order <= last; ++order) {
        for (int a = 1; a < order; ++a) {
            for (int b = 1; b < order; ++b) {
                const int g = std::gcd(a, b);
                id[a][b] = 32 * (std::min(a,b)/g) + std::max(a,b)/g;
            }
        }
        std::fill(counts, counts + 32, 0);
        int d = diagonal_score(order), e = diagonal_score(order + 1);
        cutoff = std::max(7, std::min(d, e));
        visit((1u << order) - 1, 0, 0);
        int t = 2;
        while (t <= cutoff && counts[t] == 0) ++t;
        if (counts[1] != 2 || t > cutoff || t != std::min(d,e))
            throw std::runtime_error("Unexpected minimum at order " + std::to_string(order));
        std::cout << order << ',' << d << ',' << e << ',' << t << ',' << counts[t];
        for (int s = 2; s <= 7; ++s) std::cout << ',' << counts[s];
        std::cout << std::endl;
    }
}
