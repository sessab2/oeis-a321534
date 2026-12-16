// A321531, A321532, A321534. C++17 on GCC or Clang with 128-bit integers.
// c++ -O3 -march=native -std=c++17 enumerate_rooks.cpp -o enumerate_rooks
// ./enumerate_rooks                 # summary for n = 4,...,17
// ./enumerate_rooks 14              # one n, also print its orbit representatives
// A supplied target only speeds pruning. A result is accepted only when
// at least one actual permutation attains the target or does even better.

#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

using namespace std;
using Mask = unsigned __int128;
using Perm = vector<int>;
constexpr int MAX_N = 18;
constexpr int target[] = {0,0,0,0,4,6,8,11,14,18,23,28,33,38,43,49,57,64,71};

int pop(Mask x) {
    return __builtin_popcountll((unsigned long long)x) + __builtin_popcountll(x >> 64);
}

// A gap set G whose members are at least ceil(n/2). For a primitive
// direction (p,q), p <= q and q in G, no multiple 2q can fit on the board.
// Thus a new such direction needs a distinct unresolved pair of columns
// or rows whose difference belongs to G. All directions outside G are
// allowed for free. Each gap set gives an independent upper bound.
struct Bound {
    Mask selected = 0;
    int outside = 0;
    vector<unsigned char> pending;  // at most 18*17/2 per axis

    Bound(int n, const array<Mask, MAX_N>& classes, const vector<int>& gaps) {
        for (int q : gaps) selected |= classes[q];
        for (Mask m : classes) outside += pop(m & ~selected);
        pending.resize(1u << n);
        for (unsigned free = 0; free < pending.size(); ++free)
            for (int q : gaps)
                // An endpoint i or i+q is still free, with 0 <= i < n-q.
                pending[free] += __builtin_popcount((free | (free >> q)) & ((1u << (n-q))-1));
    }
    int upper(unsigned xs, unsigned ys, Mask seen) const {
        return outside + pop(seen & selected) + pending[xs] + pending[ys];
    }
};

set<Perm> orbit(const Perm& p) {
    int n = int(p.size());
    Perm inv(n);
    for (int i = 0; i < n; ++i) inv[p[i]] = i;
    set<Perm> out;
    for (auto q : {p, inv}) {
        for (int i = 0; i < 2; ++i) {
            out.insert(q);
            for (int& y : q) y = n-1-y;
            out.insert(q);
            reverse(q.begin(), q.end());
        }
    }
    return out;
}

struct Search {
    int n, best;
    Mask dir[MAX_N][MAX_N] = {};
    vector<Bound> bounds;
    int x[MAX_N], y[MAX_N];
    Perm p;
    set<Perm> representatives;

    Search(int size) : n(size), best(target[n]), p(n) {
        array<Mask, MAX_N> classes{};
        int next = 0;
        for (int q = 1; q < n; ++q)
            for (int r = 1; r <= q; ++r) {
                int g = gcd(q, r);
                Mask bit = (g == 1 ? Mask(1) << next++ : dir[q/g][r/g]);
                dir[q][r] = dir[r][q] = bit;
                if (g == 1) classes[q] |= bit;
            }
        // Test the most constrained classes together, then all suffixes.
        vector<int> gaps;
        for (int q = (n+1)/2; q < n; ++q)
            if (pop(classes[q]) > 2*(n-q)) gaps.push_back(q);
        if (!gaps.empty()) bounds.emplace_back(n, classes, gaps);
        gaps.clear();
        for (int q = n-1; 2*q >= n; --q) {
            gaps.push_back(q);
            bounds.emplace_back(n, classes, gaps);
        }
    }

    // xs,ys are masks of unoccupied columns and rows, respectively.
    void visit(int k, unsigned xs, unsigned ys, Mask seen) {
        if (k == n) {
            int score = pop(seen);
            if (score < best) return;
            if (score > best) {
                representatives.clear();
                best = score;
            }
            representatives.insert(*orbit(p).begin());
            return;
        }
        if (k >= 4 && k <= n-3)
            for (const auto& b : bounds)
                if (b.upper(xs, ys, seen) < best) return;

        // Fix an outermost free coordinate, alternating in pairs between
        // columns and rows. Branch over every possible other coordinate.
        bool row = (k & 2) != 0;
        unsigned fixed = row ? ys : xs, choices = row ? xs : ys;
        int t = (k & 1) ? 31-__builtin_clz(fixed) : __builtin_ctz(fixed);
        for (; choices; choices &= choices-1) {
            int u = __builtin_ctz(choices);
            int a = row ? u : t, b = row ? t : u;

            // Retain at least the lexicographically least orbit member.
            // Its p[0] is minimal among all eight images' first entries.
            // Columns 0 and n-1 are filled first.
            if (k == 0 && b > n-1-b) continue;
            if (k == 1 && min(b,n-1-b) < p[0]) continue;
            if (k >= 2 && (b == 0 || b == n-1) && min(a,n-1-a) < p[0]) continue;

            Mask more = seen;
            for (int i = 0; i < k; ++i)
                more |= dir[abs(a-x[i])][abs(b-y[i])];
            x[k] = a;
            y[k] = p[a] = b;
            visit(k+1, xs ^ (1u << a), ys ^ (1u << b), more);
        }
    }

    bool run(bool verbose) {
        unsigned full = (1u << n)-1;
        visit(0, full, full, 0);
        if (representatives.empty()) {
            cerr << "No placement reached target " << target[n] << " for n=" << n << ".\n";
            return false;
        }
        int total = 0;
        for (const auto& q : representatives) {
            int size = int(orbit(q).size());
            total += size;
            if (verbose) {
                for (int v : q) cout << v+1 << " ";
                cout << "| " << size << "\n";
            }
        }
        cout << "n=" << n << " best=" << best << " placements=" << total
             << " orbits=" << representatives.size() << endl;
        return true;
    }
};

int main(int argc, char** argv) {
    if (argc == 1) {
        for (int n = 4; n <= 17; ++n)
            if (!Search(n).run(false)) return 1;
    } else {
        int n = atoi(argv[1]);
        if (n < 4 || n > MAX_N) return 1;
        if (!Search(n).run(true)) return 1;
    }
}
