# Program Verification in Dafny

Formally verified implementations of four algorithms in Dafny, proving functional correctness, optimality, and termination using pre/postconditions, loop invariants, `decreases` clauses, and helper lemmas. Built for **CS F214 (Logic in Computer Science)** at BITS Pilani, Hyderabad Campus.

## Verified Methods (`LOGIC_A2.dfy`)

- **`Clamp`** — Bounds an integer to `[low, high]` under `low <= high`, with exact case-by-case postconditions.
- **`Prime` & `IsPrime`** — Trial-division primality check verified against `forall k :: 2 <= k < val ==> val % k != 0`, with `decreases val - i` so it backs the executable `IsPrime` predicate via `by method`.
- **`LargestPrimeFactor` & `LargestPrimeFactorNoPre`** — Scans downward from `val` to `2` to prove the first prime factor found is maximal. Also discharges the existence precondition via strong induction (`PrimeFactorExists`) and small arithmetic lemmas (`DividesTransitive`, `LemmaMulMod`, `MulGe`) so Z3 can handle nonlinear divisibility.
- **`MaxProfit`** — Single-pass O(n) single-transaction max-profit algorithm. Uses ghost variables (`minIdx`, `buy`, `sell`) as explicit witnesses to prove the existential optimality postcondition with zero runtime overhead.

## Verifying and Running

Tested with Dafny 4.11:

```bash
# Verify all specifications, invariants, and lemmas
dafny verify LOGIC_A2.dfy

# Compile and run the Main() test driver (Python target)
dafny run --target:py LOGIC_A2.dfy
```
