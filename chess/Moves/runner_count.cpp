// c++ -std=c++17 -O3 chess/Moves/runner_count.cpp -o /tmp/runner && /tmp/runner
// Finite part of the runner-up count. No optimization flags are required.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using std::max;
struct Cell { int x, y; };
struct Hit { int hole, ray, saving; };
constexpr int width = 11, rim = 4*(width-1);
struct State {
    std::array<int, rim> gain{};
    std::array<int, 3*rim> saved{};
    int upper = 0;
};

struct Check {
    int n, limit, target;
    std::vector<Cell> inside, edge;
    std::vector<std::vector<Hit>> hits;
    bool queen[width][width]{};
    int winners = 0, ties = 0;
    std::vector<int> minLoss;

    Check(int n, int limit, int target=0)
        : n(n), limit(limit), target(target), minLoss(limit+1, 8*limit+1) {}

    // Direct count of moves to empty squares up to the first blocker.
    int score() const {
        int moves = 0;
        for (int x = 0; x < n; ++x) for (int y = 0; y < n; ++y) if (queen[x][y])
            for (int i = -1; i <= 1; ++i) for (int j = -1; j <= 1; ++j) if (i || j)
                for (int a=x+i, b=y+j; 0<=a && a<n && 0<=b && b<n && !queen[a][b]; a+=i, b+=j)
                    ++moves;
        return moves;
    }

    // For sides 2 to 6 keep every board that can still reach the claimed
    // second score. Open a hole and accept its loss, or fill
    // it and forgo its gain. Check every remaining leaf from scratch.
    void border(int j, const State& s, int upper) {
        if (upper < target) return;
        if (j == int(edge.size())) {
            int value = score();
            if (value > upper || value > target+1) throw std::logic_error("invalid bound");
            if (value > target) ++winners;
            if (value == target) ++ties;
            return;
        }
        auto [x,y] = edge[j];
        queen[x][y] = true;
        border(j+1, s, upper - max(0, s.gain[j]));
        queen[x][y] = false;
        border(j+1, s, upper - max(0, -s.gain[j]));
    }

    // Visit each interior subset of size at most limit once, in index order.
    // On each ray only the closest queen, hence the largest saving, counts.
    void visit(int first, int k, const State& s) {
        minLoss[k] = std::min(minLoss[k], 8*(n-2)*(n-2)-s.upper);
        if (n <= 6) border(0, s, s.upper);
        if (k == limit) return;
        for (int a = first; a < int(inside.size()); ++a) {
            State next = s;
            next.upper -= 8;
            for (auto [j,ray,delta] : hits[a]) if (delta > next.saved[ray]) {
                next.upper -= max(0, next.gain[j]);
                next.gain[j] += delta - next.saved[ray];
                next.upper += max(0, next.gain[j]);
                next.saved[ray] = delta;
            }
            auto [x,y] = inside[a];
            queen[x][y] = true;
            visit(a+1, k+1, next);
            queen[x][y] = false;
        }
    }

    void run() {
        int N = n-1;
        State start;
        start.upper = 8*(n-2)*(n-2);
        for (int x=0; x<n; ++x) for(int y=0; y<n; ++y) {
            bool side = x==0 || x==N, end = y==0 || y==N;
            if (!side && !end) inside.push_back({x,y});
            else {
                int g = side && end ? 4-N : 8-2*N;
                start.gain[edge.size()] = g;
                start.upper += max(0,g);
                edge.push_back({x,y});
            }
        }
        // A hit replaces the full distance on a ray by the distance to
        // (p,q). The three ray lengths are N, N-|x-y| and N-|x+y-N|.
        for (auto [p,q] : inside) {
            hits.emplace_back();
            for (int j=0; j<int(edge.size()); ++j) {
                auto [x,y] = edge[j];
                if (x==p || y==q) hits.back().push_back({j,3*j,N-abs(x-p)-abs(y-q)});
                if (x-y==p-q) hits.back().push_back({j,3*j+1,N-abs(x-y)-abs(x-p)});
                if (x+y==p+q) hits.back().push_back({j,3*j+2,N-abs(x+y-N)-abs(x-p)});
            }
        }
        visit(0,0,start);
        std::cout << "Side " << n;
        if (n <= 6) std::cout << "  winners " << winners << "  second " << target << "  ties " << ties;
        else {
            std::cout << "  lower bounds by interior count";
            for (int k=1; k<=limit; ++k) std::cout << "  " << minLoss[k];
        }
        std::cout << std::endl;
    }
};

int main() {
    // The second score is one below the maximum in these five cases.
    int n = 2;
    const int counts[][3] = {{3,6,8}, {16,8,20}, {39,18,56}, {75,2,8}, {127,1,4}};
    for (auto [score, first, second] : counts) {
        Check c(n, (n-2)*(n-2), score);
        c.run();
        if (c.winners != first || c.ties != second) return 1;
        ++n;
    }
    // Above these cutoffs, the line weights exclude a tie on their own.
    const std::vector<int> bounds[] = {
        {3,5,7,8,7,8,8,7,9,10,11,12}, {5,7,9}, {5,8,10,12}, {5,8,11}, {5,8,11}
    };
    for (const auto& row : bounds) {
        Check c(n, int(row.size()));
        c.run();
        int gap = std::min(n-5,5);
        for (int k=1; k<=c.limit; ++k) {
            if (c.minLoss[k] < gap || c.minLoss[k] != row[k-1]) return 1;
            if (c.minLoss[k] == gap && !(k==1 && n>=10)) return 1;
        }
        ++n;
    }
}
