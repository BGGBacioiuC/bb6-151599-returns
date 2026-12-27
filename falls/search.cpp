// Constructed-region search for the BB(6) holdout 151599.
// The per-pair transducer and left-call probability heuristic follow
// fractal-geometry-explorer's region/falls.py and region/fallsearch.cpp.
// All constructed witnesses should be replayed directly with the raw table.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <stdexcept>

#include <random>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using Line = array<int, 4>;
constexpr Line NONE = {-1, -1, -1, -1};
vector<Line> Guide;
vector<array<float, 4>> cost;
mt19937_64 rnd(403);
int CAP = 5000, STEP = 500;
float C = .1f;
int stride = 0;
// Partial deterministic finite automaton over visit letters 0,1,2,3.
struct DFA {
  vector<Line> d;
  vector<char> f;
  int root = -1;
  int add(bool end) {
    d.push_back(NONE);
    f.push_back(end);
    return d.size() - 1;
  }
  size_t size() const { return d.size(); }
  void insert(string const &x) {
    if (root < 0)
      root = add(false);
    int j = root;
    for (char a : x) {
      int l = a - '0';
      if (d[j][l] < 0) {
        int k = add(false);
        d[j][l] = k;
      }
      j = d[j][l];
    }
    f[j] = true;
  }
};
struct Op {
  int u;
  int c;
};
vector<Op> rules[2][4];
vector<string> part = {""};
vector<int> tail = {0}, first = {-1};
int intern(string w) {
  auto it = find(part.begin(), part.end(), w);
  if (it != part.end())
    return it - part.begin();
  int t = intern(w.substr(1));
  int i = part.size();
  part.push_back(w);
  tail.push_back(t);
  first.push_back(w[0] - '0');
  return i;
}
void setup() {
  auto a = [](int c, int l, string w, int r) {
    rules[c][l].push_back({intern(w), r});
  };
  a(0, 0, "", 1);
  a(0, 3, "", 1);
  a(1, 0, "02", 0);
  a(1, 1, "030", 1);
  a(1, 0, "0310", 1);
  a(1, 0, "10", 1);
  a(1, 2, "0", 0);
  a(1, 3, "10", 1);
  a(1, 2, "110", 1);
  assert(part.size() < 16);
}
// Estimate response probabilities from a fixed sample of random tapes.
// The scores only decide which nodes to retain during pruning.
struct Train {
  static constexpr int N = 220;
  int cell[N], q[N];
  vector<Line> stat;
  bool out = false;
  Train() : stat(Guide.size()) {}
  int call(int i, int x) {
    if (i < 0) {
      out = true;
      return 0;
    }
    int r;
    if (cell[i] == 0) {
      cell[i] = 1;
      r = x;
    } else {

      if (!x && call(i - 1, 0)) {
        call(i - 1, 0);
        r = 0;
      } else if (!call(i - 1, !x)) {
        cell[i] = 0;
        r = 0;
      } else if (!call(i - 1, 0)) {
        r = 1;
      } else {
        call(i - 1, 0);
        r = 0;
      }
    }
    if (out)
      return r;
    int u = 2 * x + r;
    int s = q[i];
    assert(s >= 0 && Guide[s][u] >= 0);
    stat[s][u]++;
    q[i] = Guide[s][u];
    return r;
  }
  void process(int n) {
    for (int j = 0; j < n; j++) {
      out = false;
      for (int i = 0; i < N; i++) {
        cell[i] = rnd() & 1;
        q[i] = 0;
      }
      for (int k = 0; k < 100 && !out; k++)
        call(N - 1, rnd() % 4 == 0);
    }
    for (int i = 0; i < int(stat.size()); i++)
      for (int l = 0; l < 4; l++) {
        int a = stat[i][l], b = stat[i][l ^ 1];
        float s = Guide[i][l ^ 1] < 0 ? 0 : log2f((a + b + 1.f) / (a + .5f));

        cost[i][l] = s + C;
      }
  }
};
struct VecHash {
  size_t operator()(vector<int> const &v) const {
    uint64_t x = 0x9E3779B97F4A7C15ULL;
    for (unsigned i : v)
      x = x * 0x100000001B3ULL ^ i;
    return x;
  }
};
struct MinHash {
  size_t operator()(array<int, 5> const &v) const {
    uint64_t x = 1;
    for (unsigned i : v)
      x = (x * 0x100000001B3ULL) ^ i;
    return x;
  }
};
// Compute the language of left visits that would supply one more
// pair, allowing the pair to start as either bit. A subset-construction
// node holds triples (source node, pending output, current bit) packed
// as (i << 5) | (p << 1) | c, plus a state of the left-language guide.
struct Product {
  DFA const &x;
  DFA z;
  vector<int> g;
  vector<int> topo;
  int nlive = 0;
  size_t tuples = 0;
  Product(DFA const &X) : x(X) {}
  void emit(vector<int> &a, int i, int p, int c) {
    if (p) {
      a.push_back((i << 5) | (p << 1) | c);
      return;
    }
    if (x.f[i])
      a.push_back((i << 5) | c);
    for (int l = 0; l < 4; l++) {
      auto j = x.d[i][l];
      if (j < 0)
        continue;
      for (auto e : rules[c][l])
        emit(a, j, e.u, e.c);
    }
  }
  void build() {
    unordered_map<vector<int>, int, VecHash> ids;
    ids.reserve(2 * x.size() + 20);
    vector<const vector<int> *> todo;
    auto add = [&](int s, vector<int> &v) -> int {
      if (v.empty())
        return -1;
      sort(v.begin(), v.end());
      v.erase(unique(v.begin(), v.end()), v.end());
      bool end = any_of(v.begin(), v.end(), [](int j) { return !(j & 30); });
      v.push_back(s);
      auto [it, fresh] = ids.emplace(std::move(v), todo.size());
      if (fresh) {
        todo.push_back(&it->first);
        g.push_back(s);
        z.add(end);
      }
      return it->second;
    };
    vector<int> root;
    emit(root, x.root, 0, 0);
    emit(root, x.root, 0, 1);
    z.root = add(0, root);
    for (size_t u = 0; u < todo.size(); u++) {
      if (todo.size() > 320000 || tuples > 5000000)
        throw runtime_error("product cap");
      vector<int> out[4];
      auto &v = *todo[u];
      tuples += v.size();
      for (int n = 0; n + 1 < int(v.size()); n++) {
        int j = v[n];
        int p = (j >> 1) & 15;
        if (!p)
          continue;
        int a = first[p];
        if (Guide[g[u]][a] < 0)
          continue;
        emit(out[a], j >> 5, tail[p], j & 1);
      }
      for (int a = 0; a < 4; a++)
        if (!out[a].empty()) {
          int dest = add(Guide[g[u]][a], out[a]);
          z.d[u][a] = dest;
        }
    }
  }
  void order() {
    vector<int> indeg(z.size());
    for (auto &t : z.d)
      for (int j : t)
        if (j >= 0)
          indeg[j]++;
    if (z.root < 0)
      return;
    topo.reserve(z.size());
    topo.push_back(z.root);
    for (size_t k = 0; k < topo.size(); k++)
      for (int j : z.d[topo[k]])
        if (j >= 0 && !--indeg[j])
          topo.push_back(j);
    assert(topo.size() == z.size());
  }
  float price(int j, int a) const { return cost[g[j]][a]; }
  float best = 1e15f, threshold = 1e15f;
  // Each rank is the cost of the best complete word through the node.
  // A positive stride normalizes ranks within groups of similar depth.
  // This keeps alternative prefixes alive when words have long tails.
  void prune() {
    vector<float> hi(z.size(), 1e15f), lo(z.size(), 1e15f),
        rank(z.size(), 1e15f);
    vector<int> depth(z.size());
    if (z.root < 0)
      return;
    lo[z.root] = 0;
    for (int i : topo) {
      for (int l = 0; l < 4; l++) {
        int j = z.d[i][l];
        if (j < 0)
          continue;

        lo[j] = min(lo[j], lo[i] + price(i, l));
        depth[j] = max(depth[j], depth[i] + 1);
      }
    }
    for (auto it = topo.rbegin(); it != topo.rend(); it++) {
      int i = *it;
      if (z.f[i])
        hi[i] = 0;
      for (int l = 0; l < 4; l++) {
        int j = z.d[i][l];
        if (j < 0)
          continue;

        hi[i] = min(hi[i], hi[j] + price(i, l));
      }
      rank[i] = lo[i] + hi[i];
      if (hi[i] < 1e14f)
        nlive++;
    }
    best = hi[z.root];
    if (nlive <= CAP)
      return;

    if (stride > 0) {
      vector<vector<int>> layer(z.size());
      int count = 0;
      for (int i : topo)
        if (hi[i] < 1e14f) {
          int q = depth[i] / stride;
          if (layer[q].empty())
            count++;
          layer[q].push_back(i);
        }
      int n = std::max(1, CAP / count);
      for (auto &a : layer)
        if (int(a.size()) > n) {
          nth_element(a.begin(), a.begin() + n, a.end(),
                      [&](int i, int j) { return rank[i] < rank[j]; });
          float d = max(.001f, rank[a[n]] - best);
          for (int i : a)
            rank[i] = best + (rank[i] - best) / d;
        } else
          for (int i : a)
            rank[i] = best + .0005f;
    }
    auto k = rank;
    nth_element(k.begin(), k.begin() + CAP, k.end());
    threshold = max(best + .001f, k[CAP] + .0001f);
    for (int i : topo)
      if (rank[i] > threshold) {
        z.d[i] = NONE;
        z.f[i] = 0;
      }
  }
  // Merge equivalent suffix languages in reverse topological order.
  DFA compress() {
    DFA y;
    if (z.root < 0)
      return y;
    unordered_map<array<int, 5>, int, MinHash> m;
    m.reserve(min(int(z.size()), CAP));
    vector<int> I(z.size(), -1);
    for (auto it = topo.rbegin(); it != topo.rend(); it++) {
      int i = *it;
      array<int, 5> key;
      for (int l = 0; l < 4; l++)
        key[l] = z.d[i][l] < 0 ? -1 : I[z.d[i][l]];
      key[4] = z.f[i];
      if (!key[4] && *max_element(key.begin(), key.begin() + 4) < 0)
        continue;
      auto [pos, fresh] = m.emplace(key, int(y.size()));
      if (fresh) {
        int j = y.add(key[4]);
        copy(key.begin(), key.begin() + 4, y.d[j].begin());
      }
      I[i] = pos->second;
    }
    y.root = I[z.root];
    return y;
  }
  DFA next() {
    build();
    order();
    prune();
    return compress();
  }
};
// Given one accepted output, recover a compatible input and initial bit.
// At the leftmost cut, no visits at all are needed. Repeating this step
// back to the original target reconstructs a candidate region.
pair<char, string> recover(DFA const &d, string const &w) {
  struct Node {
    int i, s, c, p, a;
  };
  for (int c : {0, 1}) {
    vector<Node> q = {{d.root, 0, c, -1, -1}};
    for (int j = 0; j < int(q.size()); j++) {
      auto t = q[j];
      if (t.s == int(w.size()) && d.f[t.i]) {
        string out;
        while (j > 0) {
          out += char('0' + q[j].a);
          j = q[j].p;
        }
        reverse(out.begin(), out.end());
        return {char('0' + c), out};
      }
      for (int l = 0; l < 4; l++)
        if (d.d[t.i][l] >= 0) {
          for (auto e : rules[t.c][l]) {
            auto &p = part[e.u];
            if (w.compare(t.s, p.size(), p) == 0)
              q.push_back({d.d[t.i][l], t.s + int(p.size()), e.c, j, l});
          }
        }
      if (q.size() > 800000)
        throw runtime_error("recovery cap");
    }
  }
  throw runtime_error("bad receipt");
}
int main(int argc, char **argv) {

  if (argc != 5) {
    cerr
        << "Usage: search beam_size max_pairs length_cost depth_group < targets"
        << endl;
    return 2;
  }
  CAP = stoi(argv[1]);
  STEP = stoi(argv[2]);
  C = stof(argv[3]);
  stride = stoi(argv[4]);
  if (CAP < 1 || STEP < 1 || stride < 0 || C < 0) {
    cerr << "Invalid parameters" << endl;
    return 2;
  }
  cin.exceptions(ios::failbit | ios::badbit);
  setup();
  int n;
  cin >> n;
  Guide.resize(n);
  cost.resize(n);
  for (auto &t : Guide)
    for (int &j : t)
      cin >> j;
  Train tr;
  tr.process(5000);
  auto t0 = clock();
  DFA x;
  int h;
  cin >> h;
  string w;
  if (h < 0) {
    cin >> x.root;
    for (int k = 0; k < -h; k++) {
      int f;
      x.add(false);
      for (auto &j : x.d.back())
        cin >> j;
      cin >> f;
      x.f.back() = f;
    }
  } else
    for (int k = 1; k <= h; k++) {
      cin >> w;
      x.insert(w);
    }
  vector<DFA> hist;
  size_t allocated = 0;
  for (int i = 1; i <= STEP; i++) {
    Product p(x);
    DFA y = p.next();
    if (i < 20 || i % 10 == 0 || y.root < 0 || y.f[y.root]) {
      cout << "step " << i << " " << p.z.size() << " " << p.nlive << " "
           << y.size() << " " << p.best << " " << p.threshold << " " << p.tuples
           << " " << double(clock() - t0) / CLOCKS_PER_SEC << " sec "
           << allocated / 1000000 << endl;
    }
    if (y.root < 0) {
      cout << "No candidates remain in this beam" << endl;
      return 1;
    }
    if (y.f[y.root]) {
      string trail, target;
      auto go = [&](DFA const &d) {
        auto [a, v] = recover(d, target);
        trail += a;
        target = std::move(v);
      };
      go(x);
      for (auto it = hist.rbegin(); it != hist.rend(); it++)
        go(*it);
      cout << "found " << trail.size() << " " << trail << " " << target << endl;
      return 0;
    }
    allocated += x.size() * (sizeof(Line) + 1);
    if (allocated > 170000000) {
      cout << "Search memory cap reached" << endl;
      return 1;
    }
    x.d.shrink_to_fit();
    x.f.shrink_to_fit();
    hist.push_back(std::move(x));
    x = std::move(y);
  }
  cerr << "Pair limit reached" << endl;
  return 1;
}
