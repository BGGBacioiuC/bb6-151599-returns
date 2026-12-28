/* Independent single-round checker, digits low at stack top */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define requirement(x)                                                         \
  do {                                                                         \
    if (!(x)) {                                                                \
      fprintf(stderr, "failed at line %d\n", __LINE__);                        \
      exit(1);                                                                 \
    }                                                                          \
  } while (0)
enum { A = 1, B, C, E, G };
static unsigned char t[40000000], old[3000];
static int n = 0, low = 0;
static inline int pop(void) {
  requirement(n > 0);
  int a = t[--n];
  if (n < low)
    low = n;
  return a;
}
static inline void add(int b) {
  requirement(n >= 0 && n < (int)sizeof(t));
  t[n++] = b;
}
static int ask(void);
static int readbit(void) {
  if (!n) {
    add(1);
    return A;
  }
  if (!pop()) {
    add(1);
    return A;
  }
  int r = ask();
  if (r == E)
    return C;
  add(0);
  add(0);
  if (r == G)
    add(1);
  return A;
}
static int ask(void) {
  if (!n) {
    add(1);
    return B;
  }
  if (!pop()) {
    if (readbit() == A)
      return B;
    add(1);
    add(1);
    return E;
  }
  int z = ask();
  if (z == E)
    return G;
  if (z == G) {
    add(0);
    add(1);
    return B;
  }
  if (readbit() == C) {
    add(1);
    add(1);
    return G;
  }
  add(1);
  return E;
}
int main(void) {
  int m = 0, ma = 0, na = 0, mi = 0, when = -1;
  for (int k = 0; k <= 24060650; k++) {
    if (k == 10090991) {
      requirement(n == 8420644 && m == 2940422);
      printf("mark %d n %d m %d\n", k, n, m);
      fflush(stdout);
      requirement(n > 3000);
      na = n;
      ma = m;
      mi = m;
      low = n;
      when = k;
      memcpy(old, t + n - 3000, 3000);
    }
    if (na && k == when + 13969659) {
      if (m < mi)
        mi = m;
      requirement(n >= 3000 && n >= na && k == 24060650);
      int same = 0;
      while (same < 3000 && old[2999 - same] == t[n - 1 - same])
        same++;
      printf("return %d n %d m %d gain %d min m %d touched %d agree %d\n", k, n,
             m, m - ma, mi, na - low, same);
      requirement(mi > 0 && m >= ma && na - low < same && low > 0);
      requirement(n == 20093738 && m == 7006978 && na - low == 618 &&
                  same == 3000 && mi == 2940420);
      printf("PASS independent suffix return\n");
      return 0;
    }
    if (m < mi)
      mi = m;
    switch (ask()) {
    case G:
      m++;
      break;
    case B:
      add(0);
      add(0);
      add(1);
      break;
    case E:
      requirement(m > 0);
      m--;
      add(1);
      add(1);
      add(0);
      add(1);
      add(0);
      add(0);
      add(1);
      break;
    default:
      requirement(0);
    }
    requirement(n > 0 && n < 39999999);
  }
  return 1;
}
