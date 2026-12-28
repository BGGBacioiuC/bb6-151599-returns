#pragma once
#include "Canon.hpp"
struct Jsim : Canon {
  bool P = false;
  int bank = 0, lmark = 0, total = 0;
  void req(string_view w) {
    step(w);
    lmark = min(lmark, low);
    total += steps;
  }
  char dispatch(char z, char y) {
    if (hist.back() == 'e') {
      if (data.back() != '2')
        throw logic_error("dispatch");
      pop();
      req("ea");
      P = true;
      bank++;
      return z;
    }
    req("bba");
    P = false;
    bank++;
    return y;
  }
  char advance() {
    lmark = data.size();
    total = 0;
    char t = hist.back();
    if (P) {
      bank--;
      if (t == 'b') {
        req("bba3a03");
        return 'p';
      }
      if (t == 'j')
        throw logic_error("unexpected j");
      P = false;
      req("3a223");
      return 'q';
    }
    if (t == 'c' || t == 'd') {
      req("g");
      if (hist.back() == 'c') {
        req("g3");
        bank++;
        return 'g';
      }
      req("a032bba");
      return 'h';
    }
    if (t == 'e') {
      req("e");
      return dispatch('u', 'v');
    }
    if (t == 'k') {
      req("be");
      return dispatch('s', 't');
    }
    if (t != 'b' || data.back() != '0')
      throw logic_error("unexpected B");
    pop();
    req("ba");
    if (hist.back() == 'c') {
      bank += 2;
      req("g");
      return 'a';
    }
    req("a32");
    return dispatch('b', 'c');
  }
};
