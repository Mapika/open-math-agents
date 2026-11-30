#ifdef NDEBUG
#error "Assertions must remain enabled"
#endif
// Pure prime-power character search: exact and higher first-digit conditions.
#include <algorithm>
#include <array>
#include <cassert>
#include <vector>
using namespace std;

struct Bin {
  int count = 0;
  int positive = 0;
  int negative = 0;
  int greatest_positive = 0;
  int greatest_negative = 0;

  void add(int c) {
    ++count;
    if (c > 0) {
      positive += c;
      greatest_positive = std::max(greatest_positive, c);
    } else {
      negative -= c;
      greatest_negative = std::max(greatest_negative, -c);
    }
  }

  int total() const { return positive - negative; }

  bool can_vanish(int pure_prime) const {
    if (count == 0)
      return true;
    if (pure_prime && total() % pure_prime != 0)
      return false;
    if (!pure_prime && count < 5 && total() % 3 != 0)
      return false;
    if (count <= 2 && total() != 0)
      return false;
    const int k = pure_prime ? pure_prime : 3;
    return k * greatest_positive <= positive + (k - 1) * negative &&
           k * greatest_negative <= negative + (k - 1) * positive;
  }
};

// Each row of words, forced or comparisons has rank entries. The caller checks
// coefficient mass < 10^6 per sum. Dot products use 64 bits for at most five
// signed 32-bit coordinates multiplied by single base-3 or base-5 digits.
static std::vector<int> output;
extern "C" const int *screens(int p, int rank, int count, const int *offsets,
                              const int *words, const int *coeff,
                              const int *forced, int forced_count,
                              const int *comparisons, int comparison_count) {
  assert(1 <= rank && rank <= 5 && p >= 11 && p < 347);
  auto md = [p](long long x) {
    int a = x % p;
    return a < 0 ? a + p : a;
  };
  using Row = std::array<int, 5>;
  // Degree-one moment equations and full phase coincidences enforce linear
  // zeros modulo p.
  std::vector<Row> constraints;
  for (int j = 0; j < count; j++) {
    Row U{};
    for (int i = offsets[j]; i < offsets[j + 1]; i++)
      for (int h = 0; h < rank; h++)
        U[h] = md(U[h] + (long long)coeff[i] * words[rank * i + h]);
    constraints.push_back(U);
  }
  for (int j = 0; j < forced_count; j++) {
    Row r{};
    for (int h = 0; h < rank; h++)
      r[h] = md(forced[j * rank + h]);
    constraints.push_back(r);
  }
  int piv[5]{}, nr = 0;
  for (int col = 0; col < rank; col++) {
    int u = nr;
    while (u < int(constraints.size()) && !constraints[u][col])
      ++u;
    if (u == int(constraints.size()))
      continue;
    swap(constraints[nr], constraints[u]);
    int inv = 1;
    while (md((long long)inv * constraints[nr][col]) != 1)
      ++inv;
    for (int t = 0; t < rank; t++)
      constraints[nr][t] = md((long long)inv * constraints[nr][t]);
    for (int k = 0; k < int(constraints.size()); k++)
      if (k != nr) {
        int a = constraints[k][col];
        for (int t = 0; t < rank; t++)
          constraints[k][t] = md(constraints[k][t] - a * constraints[nr][t]);
      }
    piv[nr++] = col;
  }
  vector<Row> basis;
  for (int col = 0; col < rank; col++) {
    if (find(piv, piv + nr, col) != piv + nr)
      continue;
    Row b{};
    b[col] = 1;
    for (int i = 0; i < nr; i++)
      b[piv[i]] = md(-constraints[i][col]);
    basis.push_back(b);
  }
  int d = basis.size();
  vector<Row> projected(offsets[count] + comparison_count);
  for (int k = 0; k < (int)projected.size(); k++) {
    auto v = k < offsets[count] ? words + rank * k
                                : comparisons + rank * (k - offsets[count]);
    for (int t = 0; t < d; t++) {
      long long x = 0;
      for (int u = 0; u < rank; u++)
        x += (long long)v[u] * basis[t][u];
      projected[k][t] = md(x);
    }
  }
  vector<array<int, 15>> quad;
  for (int j = 0; j < count; j++) {
    array<int, 15> Q{};
    int z = 0;
    for (int t = 0; t < d; t++)
      for (int h = 0; h <= t; h++, z++) {
        for (int k = offsets[j]; k < offsets[j + 1]; k++)
          Q[z] = md(Q[z] + (long long)(1 + (h != t)) * coeff[k] *
                               projected[k][h] * projected[k][t]);
      }
    if (any_of(Q.begin(), Q.end(), [](int x) { return x != 0; }))
      quad.push_back(Q);
  }
  output.assign(1, 0);
  Row y{};
  auto test = [&]() {
    for (const auto &Q : quad) {
      long long s = 0;
      int j = 0;
      for (int t = 0; t < d; t++)
        for (int h = 0; h <= t; h++)
          s += (long long)Q[j++] * y[h] * y[t];
      if (md(s))
        return;
    }
    auto value = [&](const Row &r) {
      int s = 0;
      for (int i = 0; i < d; i++)
        s += y[i] * r[i];
      return s % p;
    };
    bool exact = true, high = true;
    for (int i = 0; i < comparison_count; i++)
      if (!value(projected[offsets[count] + i])) {
        exact = false;
        break;
      }
    for (int j = 0; j < count && (exact || high); j++) {
      Bin bins[347];
      for (int i = offsets[j]; i < offsets[j + 1]; i++)
        bins[value(projected[i])].add(coeff[i]);
      for (int k = 0; k < p; k++) {
        if (bins[k].total() != bins[0].total())
          exact = false;
        if (!bins[k].can_vanish(p))
          high = false;
      }
    }
    if (exact || high) {
      output[0]++;
      output.push_back(exact + 2 * high);
      for (int j = 0; j < rank; j++) {
        int s = 0;
        for (int k = 0; k < d; k++)
          s += basis[k][j] * y[k];
        output.push_back(s % p);
      }
    }
  };
  for (int last = 0; last < d; last++) {
    y.fill(0);
    y[last] = 1;
    for (;;) {
      test();
      int j = 0;
      while (j < last && ++y[j] == p)
        y[j++] = 0;
      if (j == last)
        break;
    }
  }
  return output.data();
}
