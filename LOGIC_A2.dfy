// CS F214 Logic in Computer Science - Assignment 2 (Dafny)
// BITS Pilani, Hyderabad Campus

//
// Verifier command: dafny verify LOGIC_A2.dfy
// Execution test:   dafny run --target:py LOGIC_A2.dfy

// Task 1: Clamp
// The precondition ensures interval [low, high] is non-empty.
// Postconditions ensure res falls within [low, high] and matches the respective branch.
method Clamp(val: int, low: int, high: int) returns (res: int)
  requires low <= high
  ensures low <= res <= high
  ensures val < low ==> res == low
  ensures val > high ==> res == high
  ensures low <= val <= high ==> res == val
{
  if val < low {
    res := low;
  } else if val > high {
    res := high;
  } else {
    res := val;
  }
}

// Task 2: Prime
// Trial division across divisors k in [2, val).
// Invariant establishes that no divisor in [2, i) divides val.
// On loop completion i == val, proving primality.
// decreases val - i is maintained because Task 3 calls Prime in a 'by method' block requiring termination.
method Prime(val: int) returns (res: bool)
  requires val > 1
  ensures (res) <==> forall k :: 2 <= k < val ==> val % k != 0
{
  var i := 2;
  while i < val
    invariant 2 <= i <= val
    invariant forall k :: 2 <= k < i ==> val % k != 0
    decreases val - i
  {
    if val % i == 0 {
      return false;
    }
    i := i + 1;
  }
  return true;
}

// Predicates built on verified Prime method
predicate IsPrime(val: int)
  requires val > 1
{
  val > 1 && forall k :: 2 <= k < val ==> val % k != 0
} by method {
  var r := Prime(val);
  return r;
}

predicate IsPrimeFactor(f: int, val: int)
  requires val > 1
  requires f <= val
  requires f > 1
{
  IsPrime(f) && (val % f == 0)
} by method {
  var r := IsPrime(f);
  if ((val % f == 0) && r) { return true; }
  else { return false; }
}

// Task 3: Largest prime factor
// Searches downward from val; the first prime factor found is necessarily the largest.
// Loop invariants:
//   1 <= f <= val bounds the search space.
//   forall k :: f < k <= val ==> !IsPrimeFactor(k, val) guarantees no larger factor exists.
// The existence precondition ensures the loop cannot terminate at f == 1 without finding a factor.
method LargestPrimeFactor(val: int) returns (pf: int)
  requires val > 1
  requires exists k :: (2 <= k <= val) && IsPrimeFactor(k, val)
  ensures 2 <= pf <= val && IsPrimeFactor(pf, val)
  ensures forall k :: 2 <= k <= val && IsPrimeFactor(k, val) ==> k <= pf
{
  var f := val;
  while f >= 2
    invariant 1 <= f <= val
    invariant forall k :: f < k <= val ==> !IsPrimeFactor(k, val)
    decreases f
  {
    if IsPrimeFactor(f, val) {
      return f;
    }
    f := f - 1;
  }
  // f == 1 contradicts the existence precondition; this branch is unreachable.
  assert forall k :: 2 <= k <= val ==> !IsPrimeFactor(k, val);
  assert false;
}

// Task 3 extension: proving the existence of prime factors as a lemma

// Transitivity of divisibility: p | b and b | a ==> p | a
lemma DividesTransitive(p: int, b: int, a: int)
  requires p > 0 && b > 0
  requires a % b == 0 && b % p == 0
  ensures a % p == 0
{
  var x := a / b;
  var y := b / p;
  assert a == b * x;
  assert b == p * y;
  calc {
    a;
    == b * x;
    == (p * y) * x;
    == p * (y * x);
  }
  LemmaMulMod(p, y * x);
}

lemma LemmaMulMod(p: int, m: int)
  requires p > 0
  ensures (p * m) % p == 0
{
  var q := (p * m) / p;
  var r := (p * m) % p;
  assert p * m == p * q + r && 0 <= r < p;
  assert p * (m - q) == r;
  if m - q > 0 {
    MulGe(p, m - q);
  } else if m - q < 0 {
    MulGe(p, q - m);
    assert p * (m - q) == -(p * (q - m));
  }
}

// Multiplicative helper for induction
lemma MulGe(a: int, b: int)
  requires a > 0 && b >= 1
  ensures a * b >= a
  decreases b
{
  if b > 1 {
    MulGe(a, b - 1);
    assert a * b == a * (b - 1) + a;
  }
}

// Strong induction on val: every integer > 1 has at least one prime factor
lemma PrimeFactorExists(val: int)
  requires val > 1
  ensures exists k :: (2 <= k <= val) && IsPrimeFactor(k, val)
  decreases val
{
  if IsPrime(val) {
    assert IsPrimeFactor(val, val);
  } else {
    var d :| 2 <= d < val && val % d == 0;
    PrimeFactorExists(d);
    var p :| 2 <= p <= d && IsPrimeFactor(p, d);
    DividesTransitive(p, d, val);
    assert IsPrimeFactor(p, val);
  }
}

// Variant of LargestPrimeFactor discharging existence precondition via PrimeFactorExists
method LargestPrimeFactorNoPre(val: int) returns (pf: int)
  requires val > 1
  ensures 2 <= pf <= val && IsPrimeFactor(pf, val)
  ensures forall k :: 2 <= k <= val && IsPrimeFactor(k, val) ==> k <= pf
{
  PrimeFactorExists(val);
  pf := LargestPrimeFactor(val);
}

// Task 4: Best time to buy and sell stock
// Single-pass O(n) algorithm.
// Ghost variables (buy, sell, minIdx) record witness indices for the existential postcondition.
method MaxProfit(prices: array<int>) returns (maxProfit: int)
  requires prices.Length >= 1
  ensures forall i, j :: 0 <= i <= j < prices.Length ==> prices[j] - prices[i] <= maxProfit
  ensures exists i, j :: 0 <= i <= j < prices.Length && prices[j] - prices[i] == maxProfit
{
  var minPrice := prices[0];
  ghost var minIdx := 0;
  maxProfit := 0;
  ghost var buy, sell := 0, 0;

  var i := 1;
  while i < prices.Length
    invariant 1 <= i <= prices.Length
    invariant 0 <= minIdx < i && minPrice == prices[minIdx]
    invariant forall k :: 0 <= k < i ==> minPrice <= prices[k]
    invariant 0 <= buy <= sell < i && prices[sell] - prices[buy] == maxProfit
    invariant maxProfit >= 0
    invariant forall p, q :: 0 <= p <= q < i ==> prices[q] - prices[p] <= maxProfit
    decreases prices.Length - i
  {
    if prices[i] - minPrice > maxProfit {
      maxProfit := prices[i] - minPrice;
      buy, sell := minIdx, i;
    }
    if prices[i] < minPrice {
      minPrice := prices[i];
      minIdx := i;
    }
    i := i + 1;
  }
  assert prices[sell] - prices[buy] == maxProfit;
}

// Executable test driver
method Main()
{
  // Task 1
  var c1 := Clamp(5, 1, 10);
  var c2 := Clamp(-3, 1, 10);
  var c3 := Clamp(42, 1, 10);
  var c4 := Clamp(7, 7, 7);
  print "Clamp(5,1,10) = ", c1, "\n";
  print "Clamp(-3,1,10) = ", c2, "\n";
  print "Clamp(42,1,10) = ", c3, "\n";
  print "Clamp(7,7,7) = ", c4, "\n";

  // Task 2
  var n := 2;
  while n <= 20
  {
    var p := Prime(n);
    if p { print n, " "; }
    n := n + 1;
  }
  print "<- primes up to 20 found by Prime\n";

  // Task 3
  var vals := [2, 13, 12, 60, 97, 91, 128, 1001];
  var t := 0;
  while t < |vals|
  {
    if vals[t] > 1 {
      var lpf := LargestPrimeFactorNoPre(vals[t]);
      print "LargestPrimeFactor(", vals[t], ") = ", lpf, "\n";
    }
    t := t + 1;
  }

  // Task 4
  var a := new int[] [7, 1, 5, 3, 6, 4];
  var b := new int[] [7, 6, 4, 3, 1];
  var c := new int[] [5];
  var d := new int[] [2, 4, 1, 7, 0, 3];
  var m1 := MaxProfit(a);
  var m2 := MaxProfit(b);
  var m3 := MaxProfit(c);
  var m4 := MaxProfit(d);
  print "MaxProfit([7,1,5,3,6,4]) = ", m1, "\n";
  print "MaxProfit([7,6,4,3,1]) = ", m2, "\n";
  print "MaxProfit([5]) = ", m3, "\n";
  print "MaxProfit([2,4,1,7,0,3]) = ", m4, "\n";
}
