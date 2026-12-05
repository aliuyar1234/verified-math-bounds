// Evaluate an alternative early block exactly before paying for the suffix.
// Input rows: prime, highest exposed digit (1000 = unlimited here), delta *
// 10000.
#define main r2_certificate_main
#include "certify_r2.cpp"
#undef main
#include "digit_r2.h"
int main(int argc, char **argv) {
  if (argc != 4) {
    std::cerr << "usage: explore_digits_r2 K ENUMERATION_LIMIT DIGIT_FILE\n";
    return 2;
  }
  int k = std::stoi(argv[1]);
  U limit = std::stoull(argv[2]);
  if (k < 2 || k > 14586 || limit < 1 || limit > 1000000000000ULL)
    return 2;
  std::vector<DigitLaw> laws;
  for (int p : sieve(23))
    laws.push_back(empty_digit(p));
  std::ifstream in(argv[3]);
  U base = 0;
  int p, end, a;
  while (in >> p >> end >> a) {
    auto it = std::find_if(laws.begin(), laws.end(),
                           [&](const auto &l) { return l.p == p; });
    if (it == laws.end() || end <= it->end || (end > 10 && end != 1000) ||
        a < 0 || a > 5000)
      throw std::runtime_error("invalid digit block");
    Chunk c{p, it->end, end, a};
    base = add(base, digit_local(k, c, laws, limit));
    it->chunks.push_back(c);
    it->end = end;
  }
  for (const auto &l : laws)
    if (l.end != 1000)
      throw std::runtime_error("incomplete core");
  std::cout << "initial_cost_only " << base << " denominator " << S << "\n";
}
