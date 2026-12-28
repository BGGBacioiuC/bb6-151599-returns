#include "Words.hpp"
#include "Jsim.hpp"

// Gains between p rows. Count pairs of zero gaps after skipping gaps of one.
// After two such zeros the next non-one gap must be at least three for
// this candidate. This is stronger than just bounding the drawdown.
struct Scan {
  int previous = -1, peak = 0, worst = 0, peakRow = 0;
  int paid = 0, streak = 0, first = 0, total = 0, zeros = 0, separated = 0,
      pairs = 0, bad = 0;
  int balance = 0;
  string recent, recentGaps;
  map<string, int> hardest, restore;
  int atDrop = -1, recovered = 0;
  static string suffix(const string &s, int length) {
    return (size_t(length) > s.size() ? "..." : "") +
           s.substr(s.size() - min(s.size(), size_t(length)));
  }
  bool verbose = false;
  static int charge(char c) {
    switch (c) {
    case 'p':
      return -1;
    case 'v':
    case 'g':
    case 't':
    case 'c':
      return 1;
    case 'a':
      return 2;
    case 'q':
    case 'u':
    case 'h':
    case 's':
    case 'b':
      return 0;
    default:
      throw logic_error("unknown label");
    }
  }
  void advance(int i, char c, int actual) {
    int d = charge(c);
    balance += d;
    if (balance != actual)
      throw logic_error("balance mismatch");
    recent += c;
    if (recent.size() > 192)
      recent.erase(0, 96);
    if (balance >= peak) {
      peak = balance;
      peakRow = i + 1;
    }
    if (atDrop >= 0 && balance >= peak) {
      ++restore[suffix(recent, i - atDrop)];
      ++recovered;
      atDrop = -1;
    }
    if (d == -1 && peak - balance == 3 && atDrop < 0) {
      ++hardest[suffix(recent, i - peakRow + 1)];
      atDrop = i;
    }
    if (peak - balance > worst) {
      worst = peak - balance;
      if (verbose)
        cout << "drop " << worst << " rows " << peakRow << ".." << i << " "
             << recent.substr(recent.size() -
                              min(recent.size(), size_t(i - peakRow + 1)))
             << " " << peak << " -> " << balance << "\n";
    }
    if (d >= 0) {
      paid += d;
      return;
    }
    ++total;
    if (previous < 0) {
      first = paid;
      if (verbose)
        cout << "first loss row " << i << " preceding gains " << first << "\n";
    } else {
      recentGaps += char('0' + min(9, paid));
      if (recentGaps.size() > 96)
        recentGaps.erase(0, 48);
      if (streak == 2 && (paid == 0 || paid == 2)) {
        ++bad;
        if (verbose && bad == 1)
          cout << "first gap violation row " << i << " gaps " << recentGaps
               << " rows " << recent << "\n";
      }
      if (paid == 0) {
        ++zeros;
        if (i > previous + 1) {
          ++separated;
          if (verbose && separated == 1)
            cout << "first separated pair " << previous << ".." << i << " "
                 << recent.substr(recent.size() -
                                  min(recent.size(), size_t(i - previous + 1)))
                 << "\n";
        }
        if (++streak == 2)
          ++pairs;
      }
      if (paid >= 2)
        streak = 0;
    }
    previous = i;
    paid = 0;
  }
};

void controls() {
  // An artificial B input with a long loss run. Never use as a blank witness.
  Bits403 a;
  a.w = "1000000000101000000010001100001100000101110000000100001110010101000001"
        "0001000000001111001100111100110101010101100101101101000101110111101100"
        "1000110000110001101000001010101001010000000000010110111001010100010100"
        "01010101111001011111011100000011111011";
  a.bank = 10;
  Scan s;
  string labels;
  for (int i = 0; i < 7; ++i) {
    char c = a.row();
    labels += c;
    s.advance(i, c, a.bank - int(a.pending) - 10);
  }
  if (labels != "bpppppq" || s.worst != 5 || s.bad != 1)
    throw logic_error("artificial witness");
  Scan q;
  string word = "ppgppggp";
  int m = 0;
  for (int i = 0; i < int(word.size()); ++i) {
    m += Scan::charge(word[i]);
    q.advance(i, word[i], m);
  }
  if (q.worst != 3 || q.bad != 1)
    throw logic_error("gap test");
  cout << "controls " << labels << " drop " << s.worst << ", " << word
       << " drop " << q.worst << ", both rejected\n";
}
int main(int argc, char **argv) {
  int n = argc == 1 ? 2400000 : stoi(argv[1]);
  if (n < 100 || n > 150000000)
    throw invalid_argument("choose 100 to 150000000 rows");
  controls();
  Bits403 a;
  Jsim alt;
  alt.input("12121");
  int compare = min(n, 2400000);
  Scan s;
  s.verbose = true;
  for (int i = 0; i < n; ++i) {
    char c = a.row();
    if (i < compare) {
      char other = alt.advance();
      if (other != c || a.bank != alt.bank || a.pending != alt.P)
        throw logic_error("alternate mismatch at " + to_string(i));
    }
    s.advance(i, c, a.bank - int(a.pending));
    if (s.balance < 0) {
      cout << "terminal after " << i + 1 << " rows\n";
      return 3;
    }
  }
  cout << "rows " << n << " independently compared " << compare
       << " final balance " << s.balance << "\n";
  cout << "losses " << s.total << " zero gaps " << s.zeros << " separated "
       << s.separated << " pairs " << s.pairs << "\n";
  cout << "largest drop " << s.worst << " gap violations " << s.bad << "\n";
  cout << "first arrivals at drop three by path\n";
  for (auto &[p, count] : s.hardest)
    cout << count << " " << p << "\n";
  cout << "recoveries " << s.recovered << " by path\n";
  for (auto &[p, count] : s.restore)
    cout << count << " " << p << "\n";
  return s.first < 3 || s.worst > 3 || s.bad ? 2 : 0;
}
