// Six distinct endpoints at quinary conductor 5 or 25 and auxiliary
// prime 11..337. Every singular sublattice below rank four is returned for
// exact p-primary replay. Requires C++17 with the signed 128-bit integer
// extension, and assertions enabled.
#ifdef NDEBUG
#error "Assertions must remain enabled"
#endif
#include <bits/stdc++.h>
using namespace std;
#ifndef QUINARY_ORDER
#define QUINARY_ORDER 5
#endif
constexpr int Q = QUINARY_ORDER, DQ = Q / 5;
using Weights = std::array<int, Q>;
constexpr int C = 65521;
using V = array<int, 5>;
using Z = __int128_t;
using U = uint64_t;
int reduce(int64_t x) {
  x %= C;
  return x < 0 ? x + C : x;
}
int inv[C];
V diff(V x, V y) {
  for (int i = 0; i < 5; i++)
    x[i] -= y[i];
  return x;
}

// RREF rows are indexed by their pivot column. raw retains actual integer
// constraints.
struct Flat {
  array<V, 5> rr{};
  vector<V> raw;
  int rank = 0;
  V project(V a) const {
    V out{};
    for (int j = 0; j < 5; j++)
      if (!rr[j][j]) {
        int64_t t = a[j];
        for (int i = 0; i < 5; i++)
          if (rr[i][i])
            t -= int64_t(a[i]) * rr[i][j];
        out[j] = reduce(t);
      }
    return out;
  }
  U tag(V a) const {
    auto b = project(a);
    U u = 0;
    for (int j = 0; j < 5; j++)
      if (!rr[j][j])
        u = (u << 16) | b[j];
    return u;
  }
  Flat add(V a) const {
    Flat f = *this;
    auto b = project(a);
    int k =
        find_if(b.begin(), b.end(), [](int z) { return z != 0; }) - b.begin();
    assert(k < 5);
    int s = inv[b[k]];
    for (int &x : b)
      x = reduce(int64_t(x) * s);
    for (int j = 0; j < 5; j++)
      if (f.rr[j][j]) {
        int w = f.rr[j][k];
        for (int i = 0; i < 5; i++)
          f.rr[j][i] = reduce(int64_t(f.rr[j][i]) - int64_t(w) * b[i]);
      }
    f.rr[k] = b;
    f.rank++;
    f.raw.push_back(a);
    return f;
  }
};
struct Term {
  V v;
  Weights lane;
};
struct Cell {
  int representative;
  Weights weights;
};
struct ArrayHash {
  size_t operator()(const array<V, 5> &a) const {
    U s = 0x243f6a8885a308d3;
    for (auto r : a)
      for (auto v : r)
        s = (s ^ v) * 11400714819323198485ull;
    return s;
  }
};
vector<Term> f;
vector<V> E;
const int low = 11;
set<int> exceptional;
unordered_set<array<V, 5>, ArrayHash> memo[6];
long long nodes[6]{}, branches[6]{};
int64_t det(vector<V> rows, const vector<int> &cs) {
  int d = rows.size();
  if (d == 0)
    return 1;
  if (d == 1)
    return rows[0][cs[0]];
  int cc[5];
  for (int i = 0; i < d; i++)
    cc[i] = cs[i];
  int ds = 0;
  do {
    int s = 1;
    for (int i = 0; i < d; i++) {
      s *= rows[i][cc[i]];
      for (int j = 0; j < i; j++)
        if (cc[j] > cc[i])
          s = -s;
    }
    ds += s;
  } while (next_permutation(cc, cc + d));
  return ds;
}
int indexOf(const vector<V> &rows) {
  int result = 0;
  for (int mask = 1; mask < 32; mask++)
    if (__builtin_popcount(mask) == int(rows.size())) {
      vector<int> cs;
      for (int i = 0; i < 5; i++)
        if (mask >> i & 1)
          cs.push_back(i);
      result = gcd(result, int(det(rows, cs)));
      if (result == 1)
        break;
    }
  assert(result);
  return result;
}

struct Mon {
  array<int, 4> vars;
  int coefficient, degree;
};
vector<vector<Mon>> moments;
vector<int> primes;
Z zgcd(Z a, Z b) {
  if (a < 0)
    a = -a;
  if (b < 0)
    b = -b;
  while (b) {
    Z c = a % b;
    a = b;
    b = c;
  }
  return a;
}
// Necessary moments up to degree four, divided only by factors of 30.
void makeMoments() {
  for (int k = 1; k <= 4; k++)
    for (int b = DQ; b < Q; b++) {
      map<array<int, 4>, int> sums;
      for (const auto &t : f) {
        int c = t.lane[b] - t.lane[b % DQ];
        if (!c)
          continue;
        int cnt = 1;
        for (int i = 0; i < k; i++)
          cnt *= 5;
        for (int code = 0; code < cnt; code++) {
          int w = c, n = code;
          array<int, 4> js{};
          for (int j = 0; j < k; j++) {
            js[j] = n % 5;
            n /= 5;
            w *= t.v[js[j]];
          }
          sort(js.begin(), js.begin() + k);
          sums[js] += w;
        }
      }
      vector<Mon> poly;
      int dg = 0;
      for (auto [js, c] : sums)
        if (c) {
          poly.push_back({js, c, k});
          dg = gcd(dg, c);
        }
      if (poly.empty())
        continue;
      int sm = 1;
      for (int p : {2, 3, 5})
        while (dg % p == 0) {
          sm *= p;
          dg /= p;
        }
      for (auto &t : poly)
        t.coefficient /= sm;
      moments.push_back(poly);
    }
  sort(moments.begin(), moments.end(),
       [](auto &a, auto &b) { return a.size() < b.size(); });
}
long long ntest = 0, nlines = 0;
// A saturated rank-four row lattice leaves a primitive one-dimensional
// character.
void line(const Flat &A) {
  V h{};
  int d = 0;
  for (int j = 0; j < 5; j++) {
    vector<int> cols;
    for (int k = 0; k < 5; k++)
      if (k != j)
        cols.push_back(k);
    h[j] = (j % 2 ? -1 : 1) * det(A.raw, cols);
    d = gcd(d, h[j]);
  }
  assert(d > 0);
  for (int &i : h) {
    i /= d;
    assert(abs(i) <= 1600);
  }
  for (auto e : E)
    assert(inner_product(e.begin(), e.end(), h.begin(), 0) != 0);
  Z g = 0;
  for (const auto &poly : moments) {
    Z z = 0;
    for (auto t : poly) {
      Z v = t.coefficient;
      for (int j = 0; j < t.degree; j++)
        v *= h[t.vars[j]];
      z += v;
    }
    g = zgcd(g, z);
    if (g && g < low)
      return;
  }
  vector<int> possible;
  for (int p : primes)
    if (!g || g % p == 0)
      possible.push_back(p);
  if (possible.empty())
    return;
  nlines++;
  vector<int> values;
  int lo = INT_MAX, hi = INT_MIN;
  for (auto &t : f) {
    int b = inner_product(t.v.begin(), t.v.end(), h.begin(), 0);
    values.push_back(b);
    lo = min(lo, b);
    hi = max(hi, b);
  }
  assert(hi > lo);
  vector<Weights> bins(hi - lo + 1);
  for (int i = 0; i < (int)f.size(); i++)
    for (int l = 0; l < Q; l++)
      bins[values[i] - lo][l] += f[i].lane[l];
  bool nonconstant = false;
  for (auto &v : bins)
    for (int j = DQ; j < Q; j++)
      if (v[j] != v[j % DQ])
        nonconstant = true;
  if (!nonconstant) {
    cerr << "UNIVERSAL PHYSICAL CHARACTER" << endl;
    abort();
  }
  for (int p : possible)
    for (int order = p; order - order / p <= hi - lo; order *= p) {
      bool sep = true;
      for (auto e : E)
        if (inner_product(e.begin(), e.end(), h.begin(), 0) % order == 0) {
          sep = false;
          break;
        }
      if (!sep)
        continue;
      ntest++;
      vector<Weights> G(order);
      for (int j = 0; j <= hi - lo; j++)
        for (int c = DQ; c < Q; c++)
          G[j % order][c] += bins[j][c] - bins[j][c % DQ];
      bool exact = true;
      for (int t = order / p; t < order; t++)
        if (G[t] != G[t % (order / p)]) {
          exact = false;
          break;
        }
      assert(!exact);
    }
}

long long twists = 0, twist_candidates = 0, twist_tests = 0;
map<int, long long> exception_rows;
static int red(int64_t z, int p) {
  int x = z % p;
  return x < 0 ? x + p : x;
}
int dot5(const V &v, const V &h) {
  return inner_product(v.begin(), v.end(), h.begin(), 0);
}
bool moment_check(const V &dir, int p) {
  for (auto &poly : moments) {
    int64_t s = 0;
    for (auto &m : poly) {
      int64_t z = m.coefficient;
      for (int i = 0; i < m.degree; i++)
        z = z * dir[m.vars[i]] % p;
      s += z;
    }
    if (s % p)
      return false;
  }
  return true;
}
bool exact_fiber(const V &dir, int order, int p) {
  for (auto e : E)
    if (dot5(e, dir) % order == 0)
      return false;
  vector<Weights> B(order);
  for (const auto &t : f) {
    auto &b = B[red(dot5(t.v, dir), order)];
    for (int i = DQ; i < Q; i++)
      b[i] += t.lane[i] - t.lane[i % DQ];
  }
  for (int j = order / p; j < order; j++)
    if (B[j] != B[j % (order / p)])
      return false;
  return true;
}
int powmod(int a, int n, int p) {
  int s = 1;
  for (; n; n /= 2, a = (int64_t)a * a % p)
    if (n % 2)
      s = (int64_t)s * a % p;
  return s;
}
void check_twist(const Flat &A, int p, int power, const V &h, const V &b) {
  twists++;
  // If a comparison vanishes along both the twist and the free line, every
  // point is invalid.
  for (auto e : E)
    if (dot5(e, h) == 0 && dot5(e, b) % power == 0)
      return;
  auto eval = [&](const V &dir, int order) {
    twist_tests++;
    if (exact_fiber(dir, order, p)) {
      cerr << "TWIST ZERO p/order " << p << " " << order << endl;
      abort();
    }
  };
  V dir{};
  // All free phases of order dividing 'power'.
  for (int s = 0; s < power; s++) {
    for (int j = 0; j < 5; j++)
      dir[j] = red(b[j] + s * h[j], power);
    V unit = dir;
    int order = power;
    while (order > 1 && all_of(unit.begin(), unit.end(),
                               [&](int v) { return v % p == 0; })) {
      for (int &v : unit)
        v /= p;
      order /= p;
    }
    assert(order > 1); // with h_t a p-unit, b_t=0, b of exact order power
    if (moment_check(unit, p))
      eval(unit, order);
  }
  // For any larger order the projective first digit is the line h, independent
  // of b.
  if (!moment_check(h, p))
    return;
  twist_candidates++;
  int lo = INT_MAX, hi = INT_MIN;
  for (auto &t : f) {
    int v = dot5(h, t.v);
    lo = min(lo, v);
    hi = max(hi, v);
  }
  int bound = hi - lo;
  for (auto e : E)
    bound = max(bound, abs(dot5(e, h)));
  for (int rel = p;; rel *= p) {
    assert(int64_t(rel) * power < INT_MAX / 25);
    int order = rel * power;
    for (int scale = 1; scale < power; scale++)
      if (scale % p) {
        for (int i = 0; i < 5; i++)
          dir[i] = red(int64_t(scale) * h[i] + int64_t(rel) * b[i], order);
        eval(dir, order);
      }
    // Relative degree [Q(z_order):Q(z_power)] = rel.  If rel>bound,
    // this single conductor also detects an identically vanishing twisted
    // Laurent polynomial.
    if (rel > bound)
      break;
  }
}
// On a defect of valuation one the saturated line gains one p-torsion twist.
void exceptional_four(const Flat &A, int p) {
  assert(A.rank == 4);
  V h{};
  int D = 0;
  for (int j = 0; j < 5; j++) {
    vector<int> cols;
    for (int i = 0; i < 5; i++)
      if (j != i)
        cols.push_back(i);
    h[j] = (j % 2 ? -1 : 1) * det(A.raw, cols);
    D = gcd(D, h[j]);
  }
  assert(D && D % p == 0);
  for (int &x : h)
    x /= D;
  int t = 0;
  while (h[t] % p == 0)
    t++;
  int pp = 1;
  while (D % p == 0) {
    pp *= p;
    D /= p;
  }
  // All observed p>=17 defects have elementary exponent p. Refuse larger input.
  assert(pp == p);
  vector<int> cols;
  for (int j = 0; j < 5; j++)
    if (j != t)
      cols.push_back(j);
  array<array<int, 4>, 4> M{};
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 4; j++)
      M[i][j] = red(A.raw[i][cols[j]], p);
  array<int, 4> piv{};
  int rank = 0;
  for (int j = 0; j < 4; j++) {
    int i = rank;
    while (i < 4 && !M[i][j])
      i++;
    if (i == 4)
      continue;
    swap(M[i], M[rank]);
    int z = powmod(M[rank][j], p - 2, p);
    for (int k = 0; k < 4; k++)
      M[rank][k] = M[rank][k] * z % p;
    for (int l = 0; l < 4; l++)
      if (l != rank) {
        int w = M[l][j];
        for (int k = 0; k < 4; k++)
          M[l][k] = red(M[l][k] - w * M[rank][k], p);
      }
    piv[rank++] = j;
  }
  assert(rank == 3);
  int j = 0;
  while (find(piv.begin(), piv.begin() + rank, j) != piv.begin() + rank)
    j++;
  V b{};
  b[cols[j]] = 1;
  for (int i = 0; i < rank; i++)
    b[cols[piv[i]]] = red(-M[i][j], p);
  for (auto r : A.raw)
    assert(!red(dot5(b, r), p));
  // Once a rational line and its two-dimensional reduction modulo p agree, this
  // twisted family agrees. Store h up to sign, and b up to scaling after the
  // anchored t coordinate has been eliminated.
  int first = 0;
  while (!h[first])
    first++;
  if (h[first] < 0)
    for (int &v : h)
      v = -v;
  int firstb = 0;
  while (!b[firstb])
    firstb++;
  int sc = powmod(b[firstb], p - 2, p);
  for (int &v : b)
    v = v * sc % p;
  static set<tuple<V, int, V>> seen;
  if (seen.emplace(h, p, b).second) {
    exception_rows[p]++;
    check_twist(A, p, p, h, b);
  }
}
// Process the nonsaturated case BEFORE any memoized or repeated rational child
// is skipped.
void process_index(const Flat &A) {
  int n = indexOf(A.raw);
  for (int p : primes)
    if (n % p == 0) {
      if (A.rank == 4 && n % (p * p) != 0)
        exceptional_four(A, p);
      else {
        exceptional.insert(p);
      }
    }
}
// Induction assumes the character kills the saturation of A.
void run(const Flat &A) {
  int r = A.rank;
  if (r && any_of(E.begin(), E.end(), [&](V e) { return !A.tag(e); }))
    return;
  if (r && memo[r].count(A.rr))
    return;
  if (r >= 2)
    memo[r].insert(A.rr);
  nodes[r]++;
  if (r == 4) {
    line(A);
    return;
  }
  // At rank zero all physical support is distinct. The tag temporarily uses the
  // original index.
  vector<Cell> h;
  unordered_map<U, int> dict;
  dict.reserve(f.size());
  for (int i = 0; i < (int)f.size(); i++) {
    U key = r ? A.tag(f[i].v) : U(i);
    auto [it, ok] = dict.emplace(key, h.size());
    if (ok)
      h.push_back({i, {}});
    for (int l = 0; l < Q; l++)
      h[it->second].weights[l] += f[i].lane[l];
  }
  struct Pick {
    int n = INT_MAX, i, j, x;
  } picked;
  for (int i = 0; i < Q; i++)
    for (int j = i % DQ; j < Q; j += DQ)
      if (i != j) {
        int hit = 0, nneg = 0, anchor = -1, top = 0, total = 0;
        for (int k = 0; k < (int)h.size(); k++) {
          int c = h[k].weights[i] - h[k].weights[j];
          if (c > top) {
            anchor = k;
            top = c;
          }
          if (c < 0)
            nneg++;
          hit += max(0, c);
          total += c;
        }
        assert(total == 0);
        if (!top || nneg >= picked.n)
          continue;
        if (nneg < low || low * top > hit)
          picked = {nneg, i, j, anchor};
      }
  assert(picked.n != INT_MAX);
  auto [n, i, j, x] = picked;
  unordered_set<array<V, 5>, ArrayHash> seen;
  for (const Cell &c : h)
    if (c.weights[i] - c.weights[j] < 0) {
      auto w = diff(f[h[x].representative].v, f[c.representative].v);
      Flat child = A.add(w);
      // All p that divide the index of these physical constraints are retained
      // separately.
      process_index(child);
      if (seen.emplace(child.rr).second) {
        branches[r]++;
        run(child);
      }
    }
}
int main(int argc, char **argv) {
  assert(argc == 4 && (Q == 5 || Q == 25));
  int row = stoi(argv[1]);
  string file = argv[3];
  assert(row >= 0);
  inv[1] = 1;
  for (int i = 2; i < C; i++)
    inv[i] = reduce(C - int64_t(C / i) * inv[C % i]);
  V y, v;
  int first;
  ifstream rows(argv[2]);
  for (int i = 0; i <= row; i++)
    rows >> first >> y[0] >> y[1] >> y[2] >> y[3] >> y[4];
  assert(rows && first == 0);
  for (int a : y)
    assert(0 <= a && a < Q);
  for (int i = -1; i < 5; i++)
    for (int j = i + 1; j < 5; j++)
      if ((i < 0 ? 0 : y[i]) == y[j]) {
        V e{};
        if (i >= 0)
          e[i] = 1;
        e[j] = -1;
        E.push_back(e);
      }
  ifstream in(file);
  int c;
  while (in >> v[0] >> v[1] >> v[2] >> v[3] >> v[4] >> c) {
    int b = inner_product(v.begin(), v.end(), y.begin(), 0) % Q;
    if (b < 0)
      b += Q;
    Term t{v, {}};
    t.lane[b] = c;
    f.push_back(t);
  }
  assert(f.size() == 657);
  assert(C == 65521);
  for (int j = 2; j * j <= C; j++)
    assert(C % j);
  // Hadamard: all minors of size at most five have magnitude at most
  // 40^(5/2) < 65521. Thus the finite-field row-space membership checks are
  // rationally exact.
  for (const auto &a : f)
    for (const auto &b : f) {
      V w = diff(a.v, b.v);
      assert(dot5(w, w) <= 40);
    }
  for (V e : E)
    assert(dot5(e, e) <= 2);
  for (int p = low; p < 347; p++) {
    bool prime = true;
    for (int j = 2; j * j <= p; j++)
      if (p % j == 0)
        prime = false;
    if (prime)
      primes.push_back(p);
  }
  makeMoments();
  run(Flat{});
  cout << "lines requiring checks " << nlines << " direct conductor tests "
       << ntest << endl;
  for (int r = 0; r <= 4; r++)
    cout << r << " nodes " << nodes[r] << " branches " << branches[r] << "\n";
  cout << "twists " << twists << " with high direction " << twist_candidates
       << " direct tests " << twist_tests << " by prime ";
  for (auto [p, c] : exception_rows)
    cout << p << ":" << c << " ";
  cout << endl;
  cout << "remaining";
  for (int p : exceptional)
    cout << " " << p;
  cout << endl;
}
