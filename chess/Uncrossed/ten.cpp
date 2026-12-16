// Exhaust the 10 x 10 upper-bound cases for OEIS A003192.
// Compile with c++ -std=c++17 -O3 ten.cpp -o ten
// Optional modes: --late checks connectivity only at the end.
//                 --control lowers only the final threshold by one.
//                 --classify lowers all thresholds to cover every optimum.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <numeric>
#include <set>
#include <string>
#include <vector>

namespace {
struct Edge { int a, b; };
std::vector<Edge> edges;
std::vector<std::vector<int>> conflicts;
std::vector<int> outgoing[100], blocked, selected;
int square[100], degree[100], parent[100];
long long nodes, northwest, north, leaves, paths;
bool late, classify;
int goal = 61, quarterMin = 16, halfMin = 31;
using Route = std::vector<int>;
std::set<Route> classes, undirected;

// Traversing from either endpoint gives the same undirected path.
// Expand the eight board symmetries and retain one direction per image.
void record(const std::vector<int> (&graph)[100]) {
    int v = 0, prev = -1;
    while (v < 100 && graph[v].size() != 1) ++v;
    Route route;
    while (v < 100 && v >= 0) {
        route.push_back(v);
        int next = -1;
        for (int w : graph[v]) if (w != prev) next = w;
        prev = v;
        v = next;
    }
    assert(route.size() == 62);
    std::set<Route> orbit;
    for (int turn = 0; turn < 4; ++turn) {
        for (bool mirror : {false, true}) {
            Route image = route;
            if (mirror)
                for (int &u : image) u = 10*(u/10) + (9-u%10);
            if (image.front() > image.back()) std::reverse(image.begin(), image.end());
            orbit.insert(image);
        }
        for (int &u : route) u = 10*(u%10) + (9-u/10);
    }
    assert(!orbit.empty());
    classes.insert(*orbit.begin());
    undirected.insert(orbit.begin(), orbit.end());
}

// The first 25 squares are in the northwest quarter and the first 50
// in the north half. The diagonal order within each region is optional.
int rankOf(int v) {
    int x = v % 10, y = v / 10;
    if (y >= 5) return 200 + 10*(9-y+x) + x;
    if (x >= 5) return 100 + 10*(9-x+y) + (9-x);
    return 10*(x+y) + x;
}

int area(int a, int b, int c) {
    return (b%10-a%10)*(c/10-a/10) - (c%10-a%10)*(b/10-a/10);
}

bool cross(Edge e, Edge f) {
    auto [a,b] = e;
    auto [c,d] = f;
    return area(a,b,c)*area(a,b,d) < 0 && area(c,d,a)*area(c,d,b) < 0;
}

void prepare() {
    std::iota(parent, parent+100, 0);
    std::iota(square, square+100, 0);
    std::sort(square, square+100, [](int a, int b) { return rankOf(a) < rankOf(b); });
    for (int i = 0; i < 100; ++i) {
        int a = square[i];
        assert((i < 25) == (a%10 < 5 && a/10 < 5));
        assert((i < 50) == (a/10 < 5));
        for (int j = 0; j < i; ++j) {
            int b = square[j];
            int dx = a%10 - b%10, dy = a/10 - b/10;
            if (dx*dx + dy*dy == 5) {
                // Decide each undirected edge at its earlier square b.
                outgoing[b].push_back(int(edges.size()));
                edges.push_back({a,b});
            }
        }
    }
    assert(edges.size() == 288);
    blocked.resize(edges.size());
    conflicts.resize(edges.size());
    for (int e = 0; e < int(edges.size()); ++e)
        for (int f = 0; f < int(edges.size()); ++f)
            if (cross(edges[e], edges[f])) conflicts[e].push_back(f);
}

// The fast search keeps a forest. No path compression, so undoing
// the last union needs only the identity of the root that was moved.
int root(int v) {
    while (parent[v] != v) v = parent[v];
    return v;
}

// Independently count the nonempty components by flood fill at a leaf.
void finish(int interior, int ends) {
    ++leaves;
    std::vector<int> graph[100];
    for (int e : selected) {
        auto [a,b] = edges[e];
        graph[a].push_back(b);
        graph[b].push_back(a);
    }
    bool seen[100] = {};
    int components = 0;
    for (int i = 0; i < 100; ++i) {
        if (seen[i] || graph[i].empty()) continue;
        ++components;
        std::vector<int> stack{i};
        seen[i] = true;
        for (size_t j = 0; j < stack.size(); ++j)
            for (int v : graph[stack[j]])
                if (!seen[v]) {
                    seen[v] = true;
                    stack.push_back(v);
                }
    }
    std::printf("Leaf %lld   internal %d   endpoints %d   components %d\n",
                leaves, interior, ends, components);
    if (components == 1 && ends == 2) {
        ++paths;
        if (classify) record(graph);
    }
}

// At square i, enumerate the empty set and every feasible choice of
// one or two outgoing edges in increasing index order. Earlier squares
// have their final degrees. The current square is finalized on advancing.
void search(int i, int interior, int ends, int first = 0) {
    if (first == 0) {
        if (ends > 2 || interior + 100-i < goal) return;
        if (i <= 25 && interior + 25-i < quarterMin) return;
        if (i <= 50 && interior + 50-i < halfMin) return;
        ++nodes;
        if (i == 25) ++northwest;
        if (i == 50) ++north;
        if (i == 100) {
            finish(interior, ends);
            return;
        }
    }
    int v = square[i];
    search(i+1, interior + (degree[v] == 2), ends + (degree[v] == 1));
    if (degree[v] == 2) return;
    for (int k = first; k < int(outgoing[v].size()); ++k) {
        int e = outgoing[v][k];
        int w = edges[e].a;
        if (blocked[e] || degree[w] == 2) continue;
        int u = 0;
        if (!late) {
            u = root(w);
            int r = root(v);
            if (u == r) continue;
            parent[u] = r;
        }
        ++degree[v];
        ++degree[w];
        for (int f : conflicts[e]) ++blocked[f];
        selected.push_back(e);
        search(i, interior, ends, k+1);
        selected.pop_back();
        for (int f : conflicts[e]) --blocked[f];
        --degree[w];
        --degree[v];
        if (!late) parent[u] = u;
    }
}
} // namespace

int main(int argc, char **argv) {
    if (argc == 2 && std::string(argv[1]) == "--late") late = true;
    else if (argc == 2 && std::string(argv[1]) == "--control") goal = 60;
    else if (argc == 2 && std::string(argv[1]) == "--classify") {
        classify = true;
        goal = 60;
        halfMin = 30;
        quarterMin = 15;
    } else if (argc != 1) return 2;
    prepare();
    search(0, 0, 0);
    std::printf("Internal thresholds   %d   %d   %d\n", quarterMin, halfMin, goal);
    std::printf("Northwest %lld   North %lld   Leaves %lld   Paths %lld\n",
                northwest, north, leaves, paths);
    std::printf("Surviving prefixes %lld\n", nodes);
    if (classify) {
        std::printf("Classes %zu   Undirected %zu   Directed %zu\n",
                    classes.size(), undirected.size(), 2*undirected.size());
        for (const auto &path : classes) {
            std::printf("Representative");
            for (int v : path) std::printf(" %02d", v);
            std::printf("\n");
        }
    }
    return goal == 61 ? (paths != 0) : (paths == 0);
}
