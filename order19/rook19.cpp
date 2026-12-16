// Exhaustive order-19 check for OEIS A321531, A321532 and A321534.
// c++ -O3 -std=c++17 rook19.cpp -o rook19
// ./rook19          # canonical one-based representatives and final counts
// ./rook19 --higher # faster test of whether any score above 80 is possible
//
// The threshold is validated by the search. No asymmetry theorem is assumed.
// Method adapted from github.com/sessab2/oeis-a321534, enumeration directory.
// Developed with OpenAI ChatGPT (Codex).
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <limits>
#include <numeric>
#include <set>
#include <string>
#include <vector>

using namespace std;
using Mask = unsigned __int128;
constexpr int N = 19;
constexpr unsigned full = (1u << N) - 1;
static_assert(numeric_limits<unsigned>::digits == 32);
using Board = array<int, N>;

int pop(Mask a) {
    return __builtin_popcountll(a) + __builtin_popcountll(a >> 64);
}

// Each pair of positive gaps maps to a bit for its sorted primitive direction.
Mask direction[N][N]{};
Mask universe = 0;
void make_directions() {
    int next = 0;
    for (int b = 1; b < N; ++b) {
        for (int a = 1; a <= b; ++a) {
            int g = gcd(a,b);
            Mask bit = g == 1 ? Mask(1) << next++ : direction[a/g][b/g];
            direction[a][b] = direction[b][a] = bit;
            universe |= bit;
        }
    }
    assert(next == 102 && pop(universe) == 102);
}

// Either component of a reduced direction may be in G. Such a direction
// must occur at scale one, since 2h >= N for every h in G.
// Any unseen direction touching G requires a still unresolved column or
// row pair of gap in G. In a completion each such axis pair determines
// exactly one pair of rooks. Counting both axes can only overestimate.
struct Bound {
    Mask touches = 0;
    int outside;
    vector<unsigned char> pending;

    explicit Bound(const vector<int>& gaps) : pending(1u << N) {
        for (int h : gaps) {
            assert(2*h >= N && h < N);
            for (int a = 1; a < N; ++a)
                if (gcd(a,h) == 1) touches |= direction[a][h];
        }
        outside = pop(universe & ~touches);
        for (unsigned free = 0; free <= full; ++free) {
            for (int h : gaps) {
                // A pair i, i+h is unresolved if either endpoint is free.
                unsigned left = (1u << (N-h)) - 1;
                pending[free] += __builtin_popcount((free | (free >> h)) & left);
            }
        }
    }

    int upper(Mask seen, unsigned xs, unsigned ys) const {
        return outside + pop(seen & touches) + pending[xs] + pending[ys];
    }
};

set<Board> images(const Board& p) {
    Board inverse{};
    for (int x = 0; x < N; ++x) inverse[p[x]] = x;
    set<Board> orbit;
    for (Board q : {p, inverse}) {
        for (int i = 0; i < 2; ++i) {
            orbit.insert(q);
            for (int& y : q) y = N-1-y;
            orbit.insert(q);
            reverse(q.begin(), q.end());
        }
    }
    return orbit;
}

struct Search {
    vector<Bound> bounds;
    Board p{}, x{}, y{};
    set<Board> reps;
    int best;

    explicit Search(int threshold) : best(threshold) {
        for (const auto& gaps : vector<vector<int>>{
            {13,16,17,18}, {13,15,16,17,18}, {11,13,16,17,18},
            {13,14,15,16,17,18}, {11,13,14,15,16,17,18}
        }) bounds.emplace_back(gaps);
        assert(bounds.front().upper(0, full, full) == 82);
    }

    void visit(int k, unsigned xs, unsigned ys, Mask seen) {
        if (k == N) {
            int score = pop(seen);
            if (score < best) return;
            if (score > best) { reps.clear(); best = score; }
            reps.insert(*images(p).begin());
            return;
        }
        // Strict inequality preserves every tie.
        if (k >= 2)
            for (const auto& b : bounds)
                if (b.upper(seen, xs, ys) < best) return;

        // Fill an outermost free column or row. Try all free coordinates
        // on the other axis, subject only to necessary symmetry conditions.
        bool row = (k & 2) != 0;
        unsigned fixed = row ? ys : xs, choices = row ? xs : ys;
        int t = (k & 1) ? 31-__builtin_clz(fixed) : __builtin_ctz(fixed);
        for (; choices; choices &= choices-1) {
            int u = __builtin_ctz(choices);
            int a = row ? u : t, b = row ? t : u;

            // For the least image, p[0] is smallest among the eight edge
            // distances. Columns 0 and N-1 are assigned first, in order.
            if (k == 0 && b > N-1-b) continue;
            if (k == 1 && min(b,N-1-b) < p[0]) continue;
            if (k >= 2 && (b == 0 || b == N-1) && min(a,N-1-a) < p[0]) continue;

            Mask more = seen;
            for (int i = 0; i < k; ++i)
                more |= direction[abs(a-x[i])][abs(b-y[i])];
            x[k] = a;
            y[k] = p[a] = b;
            visit(k+1, xs ^ (1u << a), ys ^ (1u << b), more);
        }
    }
};

int main(int argc, char** argv) {
    bool higher = argc == 2 && string(argv[1]) == "--higher";
    if (argc != 1 && !higher) {
        cerr << "Usage: rook19 [--higher]\n";
        return 2;
    }
    make_directions();
    Search search(higher ? 81 : 80);
    search.visit(0, full, full, 0);
    if (search.reps.empty()) {
        if (higher) { cout << "No board scores 81 or more.\n"; return 0; }
        cerr << "No board reached the proposed lower bound.\n";
        return 1;
    }
    size_t total = 0;
    for (const auto& p : search.reps) {
        size_t count = images(p).size();
        total += count;
        for (int v : p) cout << v+1 << " ";
        cout << "| " << count << "\n";
    }
    cout << "n=19 best=" << search.best << " placements=" << total
         << " orbits=" << search.reps.size() << "\n";
    return higher ? 1 : 0;
}
