#pragma once
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
using namespace std;
// Bit strings read from the right. 40345 is the base parameter after four
// arithmetic rounds. The explicit continuation stack implements the calls
// read (r) and ask (q) in Proof/Phase-403/rank.py. The continuation x
// handles read on a final 1. The continuation y resolves ask after B.
struct Bits403 {
  string w = "1001110110011001", todo;
  int bank = 0;
  bool pending = false;
  void need(bool b) {
    if (!b)
      throw logic_error("inconsistent bits");
  }
  char run(bool ask) {
    char call = ask ? 'q' : 'r';
    for (;;) {

      if (call == 'q' || call == 'r') {
        if (w.empty()) {
          w += '1';
          call = call == 'q' ? 'B' : 'A';
        } else {
          char c = w.back();
          w.pop_back();
          if (call == 'r') {
            if (c == '0') {
              w += '1';
              call = 'A';
            } else {
              todo += 'x';
              call = 'q';
              continue;
            }
          } else {
            todo += c;
            call = c == '0' ? 'r' : 'q';
            continue;
          }
        }
      }
      if (todo.empty())
        return call;
      char c = todo.back();
      todo.pop_back();
      switch (c) {
      case '0':
        if (call == 'A')
          call = 'B';
        else {
          need(call == 'C');
          w += "11";
          call = 'E';
        }
        break;
      case '1':
        if (call == 'G') {
          w += "01";
          call = 'B';
        } else if (call == 'E')
          call = 'G';
        else {
          need(call == 'B');
          todo += 'y';
          call = 'r';
        }
        break;
      case 'y':
        if (call == 'C') {
          w += "11";
          call = 'G';
        } else {
          need(call == 'A');
          w += "1";
          call = 'E';
        }
        break;
      case 'x':
        if (call == 'E')
          call = 'C';
        else {
          if (call == 'G')
            w += "001";
          else {
            need(call == 'B');
            w += "00";
          }
          call = 'A';
        }
        break;
      default:
        need(false);
      }
    }
  }
  char convert(char onC, char onA) {
    if (run(false) == 'C') {
      need(onC != '!');
      pending = true;
      return onC;
    }
    need(run(false) == 'A');
    w += '1';
    pending = false;
    return onA;
  }
  char row() {
    need(!w.empty() && w.back() == '1');
    if (pending) {
      need(bank > 0);
      --bank;
      w += "11001111";
      return convert('p', 'q');
    }
    switch (run(true)) {
    case 'G':
      if (run(false) == 'C') {
        w += "11";
        ++bank;
        return 'g';
      }
      w += "00111";
      return convert('!', 'h');
    case 'E':
      ++bank;
      return convert('u', 'v');
    case 'B':
      ++bank;
      if (run(false) == 'C') {
        w += "11";
        return convert('s', 't');
      }
      need(w.size() >= 2 && w[w.size() - 1] == '0' && w[w.size() - 2] == '0');
      w.pop_back();
      w.back() = '1';
      if (run(false) == 'C') {
        ++bank;
        return 'a';
      }
      w += "111";
      return convert('b', 'c');
    }
    throw logic_error("unknown answer");
  }
};
