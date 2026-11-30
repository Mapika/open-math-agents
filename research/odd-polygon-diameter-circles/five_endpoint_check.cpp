#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

// Exact finite-field exclusion for the five distinct endpoint indices
// (0,b,c,e,f). U and V represent twice the projected point and twice its
// conjugate.
template <std::int64_t modulus>
void test(int p, int max_order, std::int64_t root) {
  using I = std::int64_t;
  for (I d = 2; d * d <= modulus; d++)
    assert(modulus % d);
  std::vector<I> powers(max_order + 1, 1);
  for (int i = 1; i <= max_order; i++)
    powers[i] = powers[i - 1] * root % modulus;
  assert(powers[max_order] == 1 && powers[max_order / p] != 1);
  for (int q = p; q <= max_order; q *= p) {
    const int stride = max_order / q;
    std::vector<I> z(q), w(q);
    for (int i = 0; i < q; i++) {
      z[i] = powers[i * stride];
      w[i] = powers[(q - i) * stride];
    }
    std::uint64_t tested = 0, zero = 0;
    for (int anchor = 0; anchor < 4; anchor++) {
      std::array<std::vector<int>, 4> list;
      for (int j = 0; j < 4; j++)
        for (int v = 1; v < q; v++)
          if (j == anchor ? v == 1 : j > anchor || v % p == 0)
            list[j].push_back(v);
      for (int b : list[0])
        for (int c : list[1])
          if (b != c) {
            I u = (1 + z[b] + z[c] + modulus - z[(b + c) % q]) % modulus;
            I v = (1 + w[b] + w[c] + modulus - w[(b + c) % q]) % modulus;
            I product = u * v % modulus;
            for (int e : list[2])
              if (e != b && e != c) {
                // Multiply F by f: (2/e-V) f² + (UV-U/e-Ve) f + 2e-U.
                I a = (2 * w[e] - v + modulus) % modulus;
                I d = (product - u * w[e] % modulus - v * z[e] % modulus +
                       2 * modulus) %
                      modulus;
                I h = (2 * z[e] - u + modulus) % modulus;
                for (int f : list[3])
                  if (f != e && f != b && f != c) {
                    tested++;
                    if ((a * z[(2 * f) % q] + d * z[f] + h) % modulus == 0) {
                      zero++;
                      if (zero <= 10)
                        std::cout << "possible " << q << " " << b << " " << c
                                  << " " << e << " " << f << "\n";
                    }
                  }
              }
          }
    }
    auto ordered = [](std::uint64_t size) {
      return size < 4 ? std::uint64_t{0}
                      : size * (size - 1) * (size - 2) * (size - 3);
    };
    assert(tested * (q - q / p) == ordered(q - 1) - ordered(q / p - 1));
    assert(zero == 0);
    std::cout << "order " << q << " tested " << tested << " modular zeros "
              << zero << std::endl;
  }
}
int main() {
  test<1000000891>(3, 243, 972080132);
  test<1000003751>(5, 625, 168264434);
}
