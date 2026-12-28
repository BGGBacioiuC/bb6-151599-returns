#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <ctime>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string_view>
#include <vector>
using namespace std;
struct Canon {
  static inline constexpr string_view states = "cdebjk", alphabet = "0123abcge";
  static inline constexpr string_view app[6] = {"jc--", "be--", "kee-",
                                                "bejc", "bdjc", "beb-"};
  static inline constexpr string_view tbl[4][5] = {
      {"1", "2", "", "", ""},
      {"a0", "", "cba0", "cba", "aa2"},
      {"3", "b0", "", "", "ea2"},
      {"", "", "bba0", "bba", ""}};
  static inline constexpr string_view fix[6][4] = {{"", "", "g00", "g01"},
                                                   {"", "", "g00", "g01"},
                                                   {"", "", "", "e0"},
                                                   {},
                                                   {},
                                                   {"", "", "", "be0"}};
  static inline int st(char t) {
    return t == 'c'   ? 0
           : t == 'd' ? 1
           : t == 'e' ? 2
           : t == 'b' ? 3
           : t == 'j' ? 4
           : t == 'k' ? 5
                      : -1;
  }
  static inline char dest(char t, char d) { return app[st(t)][d - '0']; }
  static string_view leaf(char t, char c) {
    if (t == 'e' && c == 'a')
      return "10";
    if (t == 'e' && c == 'e')
      return "1002";
    throw logic_error("top");
  }
  static string_view rule(char d, char t, char c) {
    if (c < '4')
      return fix[st(t)][c - '0'];
    if (d == '_')
      return leaf(t, c);
    int k = c == 'a' ? 0 : c == 'b' ? 1 : c == 'c' ? 2 : c == 'g' ? 3 : 4;
    if (k == 3 && t == 'd')
      return "acba";
    if ((k == 0 && t == 'c') || (k == 1 && st(t) < 3) || (k == 2 && t != 'c') ||
        (k == 3 && st(t) > 1) || (k == 4 && t != 'e'))
      throw logic_error("bad state");
    auto z = tbl[d - '0'][k];
    if (z.empty())
      throw logic_error("bad rule");
    return z;
  }
  static pair<string_view, int> term(char d, char t) {
    if (d == '_')
      return {"1003221", -1};
    if (d == '0')
      return {"21", 0};
    if (d == '1') {
      if (t == 'e')
        return {"aa3221", -1};
      return {t == 'd' ? "acba" : "cba", 1};
    }
    if (d == '3')
      return {"bba", 1};
    if (st(t) >= 3)
      return {"b01", 0};
    if (t == 'e')
      return {"ea3221", -1};
    throw logic_error("term");
  }
  string data = "_", hist = "e", q;
  int low = 0, steps = 0, extra = 0, shrink = 0, peak = 0, lim = 100000000;
  void add(string_view w) {
    for (auto i = w.rbegin(); i != w.rend(); i++)
      q += *i;
  }
  void push(char a) {
    char f = dest(hist.back(), a);
    if (f == '-')
      throw logic_error("push");
    hist += f;
    data += a;
  }
  void input(string w) {
    hist = "e";
    data = "_";
    for (char a : w)
      if (a != '_')
        push(a);
  }
  void pop() {
    if (data.size() > 1) {
      data.pop_back();
      hist.pop_back();
      low = min(low, (int)data.size());
    }
  }
  template <class Hook> int tick(Hook &cb, string_view init = {}) {
    steps = peak = 0;
    low = data.size();
    int d = 0;
    if (init.empty()) {
      auto tr = term(data.back(), hist.back());
      d = tr.second;
      add(tr.first);
      cb(*this, '!', tr.first, d);
      if (data.size() == 1)
        extra += 2;
      pop();
    } else
      add(init);
    while (q.size()) {
      if (++steps > lim)
        throw overflow_error("steps");
      peak = max(peak, int(q.size()));
      char a = q.back();
      q.pop_back();
      auto w = rule(data.back(), hist.back(), a);
      if (a < '4') {
        cb(*this, a, w, 0);
        if (w.empty()) {
          push(a);
          continue;
        }
      } else {
        cb(*this, a, w, 0);
        if (data.size() == 1)
          extra += a == 'a' ? 1 : 2;
        pop();
      }
      add(w);
    }
    return d;
  }
  int step(string_view w = {}) {
    auto skip = [](auto &, char, string_view, int) {};
    return tick(skip, w);
  }
  static string tr(string_view dig, string_view st, int k, int mode) {
    string x;
    for (int a = (int)dig.size() - 1; a >= max(0, k); --a) {
      if (mode == 0)
        x += dig[a];
      else
        x += dig[a] == '_' ? '_'
                           : char('A' + 4 * Canon::st(st[a]) + dig[a] - '0');
    }
    return x;
  }
};
