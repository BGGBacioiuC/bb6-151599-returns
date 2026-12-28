#include "Words.hpp"
#include <map>

int main(int argc, char **argv) {
  if (argc != 2)
    throw invalid_argument("usage: lows ROW_COUNT");
  int n = stoi(argv[1]);
  if (n < 1 || n > 150000000)
    throw invalid_argument("choose 1 to 150000000 rows");
  Bits403 a;
  int peak = 0;
  map<string, int> counts;
  int at = -1;
  string p = "00101001011001001001",
         second = "011001010010110111111001101001110111000010011110100001",
         probe;
  int missing = 0;
  string w;
  for (int i = 0; i < n; ++i) {
    char k = a.row();
    w += k;
    if (w.size() > 98)
      w.erase(0, 43);
    int b = a.bank - int(a.pending);
    peak = max(peak, b);
    if (peak - b >= 4)
      throw logic_error("drop >=4");
    if (k == 'p' && peak - b == 3) {
      if (at >= 0)
        throw logic_error("overlap");
      at = i;
      probe = a.w.substr(a.w.size() - min(size_t(62), a.w.size()));
      cout << i << " " << probe << " " << w.substr(w.size() - 13) << " ";
    }
    if (at >= 0 && peak == b) {
      string q = w.substr(w.size() - (i - at));
      auto tail = [&](string a) {
        return probe.size() >= a.size() &&
               probe.substr(probe.size() - a.size()) == a;
      };
      string tag = tail(p) ? "primary" : tail(second) ? "secondary" : "other";
      counts[tag + " " + q]++;
      if (tag == "other")
        ++missing;
      cout << q << " " << tag << endl;
      at = -1;
    }
    if (i % 10000000 == 9999999)
      cerr << i + 1 << " missing " << missing << endl;
  }
  for (auto &[s, k] : counts)
    cerr << k << " " << s << endl;
}
