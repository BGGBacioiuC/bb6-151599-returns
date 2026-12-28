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
static int n = 0, low = 0, open_end = 0;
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
    requirement(!open_end);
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
    requirement(!open_end);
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

static void step(int *m) {
  switch (ask()) {
  case G:
    (*m)++;
    break;
  case B:
    add(0);
    add(0);
    add(1);
    break;
  case E:
    requirement(*m > 0);
    (*m)--;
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
}
int main(void) {
  int m = 0;
  for (int k = 0; k < 10090991; k++)
    step(&m);
  requirement(n == 8420644 && m == 2940422);
  printf("prefix rounds 10090991 length %d blocks %d\n", n, m);
  memcpy(old, t + n - 3000, 3000);
  printf("suffix ");
  for (int k = 0; k < 3000; k++)
    putchar('0' + old[k]);
  putchar('\n');
  fflush(stdout);
  /* The remaining higher bits are inaccessible. The two base cases fail
     on an empty stack. A call to either would invalidate the certificate. */
  open_end = 1;
  memcpy(t, old, 3000);
  m = 3;
  low = n = 3000;
  int minimum = m;
  for (int k = 0; k < 13969659; k++) {
    step(&m);
    if (m < minimum)
      minimum = m;
  }
  requirement(n == 11676094 && m == 4066559 && minimum == 1);
  requirement(low == 2382);
  requirement(memcmp(old, t + n - 3000, 3000) == 0);
  printf(
      "piece rounds 13969659 length %d blocks %d minimum %d deepest read %d\n",
      n, m, minimum, 3000 - low);
  puts("PASS repeatable segment from a 3000-bit suffix and 3 blocks");
  return 0;
}
