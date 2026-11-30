#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <set>
#include <vector>
using V = std::array<int, 5>;
struct Factor {
  V powers;
  int c;
};
struct Jet {
  std::vector<Factor> terms;
  int degree;
};
struct Form {
  V d;
  int type;
};
static thread_local std::vector<Form> kept;
static int rem(long long p, int n) {
  int x = p % n;
  return x < 0 ? x + n : x;
}
extern "C" int forms(int p, int rank, int count, const int *edges,
                     const int *terms, const int *coeff, const int *forced,
                     int nf, const int *cmp, int nc) {
  assert(rank > 0 && rank <= 5 && p >= 7 && p < 350);
  kept.clear();
  std::vector<int> inv(p), sqrt(p, -1);
  for (int i = 1; i < p; ++i)
    for (int j = 1; j < p; ++j)
      if (i * j % p == 1) {
        inv[i] = j;
        break;
      }
  for (int i = 0; i < p; ++i)
    sqrt[i * i % p] = i;
  std::vector<V> monomials;
  for (int n = 1; n <= 6; ++n) {
    V v{};
    auto gen = [&](auto &&self, int j, int left) -> void {
      if (j == rank - 1) {
        v[j] = left;
        monomials.push_back(v);
        return;
      }
      for (v[j] = 0; v[j] <= left; ++v[j])
        self(self, j + 1, left - v[j]);
    };
    gen(gen, 0, n);
  }
  int fact[] = {1, 1, 2, 6, 24, 120, 720};
  std::vector<Jet> jets;
  if (rank >= 3 && p >= 11) {
    int stop = std::min(count, 5);
    for (int k = 1; k <= 6 && jets.size() < 7; ++k) {
      for (int j = 0; j < stop; ++j) {
        Jet g;
        g.degree = k;
        int normal = 0;
        for (auto v : monomials) {
          int d = 0;
          for (auto z : v)
            d += z;
          if (d != k)
            continue;
          int fac = fact[k];
          for (int z : v)
            fac /= fact[z];
          long long sum = 0;
          for (int t = edges[j]; t < edges[j + 1]; ++t) {
            int c = rem(coeff[t], p);
            for (int i = 0; i < rank; ++i)
              for (int a = 0; a < v[i]; ++a)
                c = c * rem(terms[t * rank + i], p) % p;
            sum += c;
          }
          int c = rem(sum * fac, p);
          if (c) {
            if (!normal)
              normal = inv[c];
            g.terms.push_back({v, c * normal % p});
          }
        }
        if (g.terms.empty())
          continue;
        bool exists = false;
        for (auto &h : jets)
          if (h.terms.size() == g.terms.size()) {
            bool same = true;
            for (size_t i = 0; i < g.terms.size(); ++i)
              if (h.terms[i].powers != g.terms[i].powers ||
                  h.terms[i].c != g.terms[i].c) {
                same = false;
                break;
              }
            exists |= same;
          }
        if (!exists)
          jets.push_back(g);
      }
    }
  }
  // With m<p-1, the mth moment of every possible first-digit bin row vanishes
  // in Fp. The scalar coefficients are either all equal (order p) or all 0 mod
  // p (higher).
  for (int j = 0; j < nf; ++j) {
    Jet g;
    g.degree = 1;
    for (int k = 0; k < rank; ++k)
      if (rem(forced[j * rank + k], p)) {
        V m{};
        m[k] = 1;
        g.terms.push_back({m, rem(forced[j * rank + k], p)});
      }
    if (!g.terms.empty())
      jets.push_back(g);
  }
  std::sort(jets.begin(), jets.end(), [](auto &a, auto &b) {
    if (a.degree != b.degree)
      return a.degree < b.degree;
    return a.terms.size() < b.terms.size();
  });
  if (jets.size() > 7)
    jets.resize(7);
  std::array<int, 5> order{};
  for (int i = 0; i < rank; ++i)
    order[i] = i;
  if (!jets.empty()) {
    int best = -1, score = -1;
    for (int i = 0; i < rank; ++i) {
      int s = 0;
      for (size_t j = 0; j < jets.size(); ++j) {
        int mx = 0;
        for (auto &t : jets[j].terms)
          mx = std::max(mx, t.powers[i]);
        s += (int(jets.size()) - int(j)) * std::min(mx, 2);
      }
      if (s > score) {
        best = i;
        score = s;
      }
    }
    std::swap(order[best], order[rank - 1]);
  }
  std::set<std::vector<int>> seen;
  V v{};
  auto full = [&] {
    auto dot = [&](const int *w) {
      long long s = 0;
      for (int k = 0; k < rank; ++k)
        s += (long long)w[k] * v[k];
      return rem(s, p);
    };
    for (int i = 0; i < nf; ++i)
      if (dot(forced + i * rank))
        return;
    bool terminal = true, deeper = true;
    for (int i = 0; i < nc && terminal; ++i)
      if (!dot(cmp + i * rank))
        terminal = false;
    int bin[350];
    for (int j = 0; j < count && (deeper || terminal); ++j) {
      std::fill(bin, bin + p, 0);
      for (int i = edges[j]; i < edges[j + 1]; ++i)
        bin[dot(terms + rank * i)] += coeff[i];
      for (int i = 0; i < p && (deeper || terminal); ++i) {
        if (bin[i] != bin[0])
          terminal = false;
        if (bin[i] % p)
          deeper = false;
      }
    }
    if (terminal || deeper) {
      if (!terminal) {
        // The equal-phase partition is all that the higher recursion uses.
        std::vector<int> key;
        key.reserve(edges[count] + nc);
        for (int j = 0; j < count; ++j) {
          std::fill(bin, bin + p, -1);
          for (int i = edges[j]; i < edges[j + 1]; ++i) {
            int &b = bin[dot(terms + rank * i)];
            if (b < 0)
              b = i;
            key.push_back(b);
          }
        }
        for (int i = 0; i < nc; ++i)
          key.push_back(dot(cmp + i * rank) == 0);
        if (!seen.insert(std::move(key)).second)
          return;
      }
      kept.push_back({v, int(terminal) + 2 * int(deeper)});
    }
  };
  int inner = order[rank - 1];
  v[inner] = 1;
  full();
  v[inner] = 0;
  if (rank == 1)
    return int(kept.size());
  int pw[350][7];
  for (int u = 0; u < p; ++u) {
    pw[u][0] = 1;
    for (int d = 1; d <= 6; ++d)
      pw[u][d] = u * pw[u][d - 1] % p;
  }
  using Poly = std::array<int, 7>;
  struct Grid {
    int c[7][7];
  };
  auto plane = [&](bool first) {
    int mid = order[rank - 2];
    std::vector<Grid> A;
    for (auto &jet : jets) {
      Grid G{};
      for (auto &f : jet.terms) {
        int c = f.c;
        for (int i = 0; i < rank - 2; ++i)
          c = c * pw[v[order[i]]][f.powers[order[i]]] % p;
        int &t = G.c[f.powers[inner]][f.powers[mid]];
        t += c;
        if (t >= p)
          t -= p;
      }
      A.push_back(G);
    }
    for (int z = first ? 1 : 0; z < (first ? 2 : p); ++z) {
      v[mid] = z;
      std::vector<Poly> dict;
      auto spec = [&](const Grid &g, int d) {
        Poly a{};
        for (int j = 0; j <= d; ++j) {
          int s = 0;
          for (int k = 0; k <= d - j; ++k)
            s += g.c[j][k] * pw[z][k];
          a[j] = s % p;
        }
        return a;
      };
      Poly g{};
      int deg = -1;
      for (size_t j = 0; j < A.size(); ++j) {
        Poly h = spec(A[j], jets[j].degree);
        int b = 6;
        while (b >= 0 && !h[b])
          --b;
        if (b < 0)
          continue;
        dict.push_back(h);
        if (deg < 0) {
          g = h;
          deg = b;
        } else {
          while (b >= 0) {
            if (deg < b) {
              std::swap(g, h);
              std::swap(deg, b);
            }
            if (!b) {
              g = h;
              deg = 0;
              break;
            }
            int t = g[deg] * inv[h[b]] % p;
            for (int k = 0; k <= b; ++k)
              g[k + deg - b] = rem(g[k + deg - b] - t * h[k], p);
            while (deg >= 0 && !g[deg])
              --deg;
            if (deg < 0) {
              g = h;
              deg = b;
              break;
            }
          }
        }
        if (deg <= 1)
          break;
      }
      auto emit = [&](int i) {
        v[inner] = i;
        full();
      };
      if (deg < 0) {
        for (int i = 0; i < p; ++i)
          emit(i);
      }
      if (deg == 1)
        emit(rem(-g[0] * inv[g[1]], p));
      if (deg == 2) {
        int s = sqrt[rem(g[1] * g[1] - 4 * g[2] * g[0], p)];
        if (s >= 0) {
          int u = inv[2 * g[2] % p];
          emit(rem((-g[1] + s) * u, p));
          if (s)
            emit(rem((-g[1] - s) * u, p));
        }
      }
      if (deg > 2)
        for (int i = 0; i < p; ++i) {
          int w = 0;
          for (int j = 0; j <= deg; ++j)
            w += g[j] * pw[i][j];
          if (w % p == 0)
            emit(i);
        }
    }
    v[mid] = v[inner] = 0;
  };
  plane(true);
  for (int pivot = rank - 3; pivot >= 0; --pivot) {
    v[order[pivot]] = 1;
    bool more = true;
    while (more) {
      plane(false);
      int j = rank - 3;
      while (j > pivot && ++v[order[j]] == p) {
        v[order[j]] = 0;
        --j;
      }
      more = j > pivot;
    }
    v[order[pivot]] = 0;
  }
  return int(kept.size());
}
extern "C" int row(int i, int *v) {
  std::copy(kept[i].d.begin(), kept[i].d.end(), v);
  return kept[i].type;
}
