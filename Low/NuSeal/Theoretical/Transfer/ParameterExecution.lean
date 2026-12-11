import Theoretical.Source.SourceEncoding

/-! # Bounded executable original-parameter searches

The implementation scans lazily, not by allocating the whole prime interval.
Correctness refines the established least-prime/order mathematical definitions.
The explicit iteration bounds are not a bit-complexity theorem for primality.
-/
namespace NuSeal.ParameterExecution

/-- Increasing bounded search; it stops at the first success without allocating
an interval list. Every arithmetic operation is ordinary executable Nat code. -/
def firstWithin (predicate : Nat → Bool) : Nat → Nat → Option Nat
  | _, 0 => none
  | start, fuel+1 => if predicate start then some start else firstWithin predicate (start+1) fuel

theorem firstWithin_eq_find (predicate : Nat → Bool) (start fuel : Nat) :
    firstWithin predicate start fuel = (List.range' start fuel).find? predicate := by
  induction fuel generalizing start with
  | zero => simp [firstWithin]
  | succ fuel ih =>
    cases hp : predicate start <;> simp [firstWithin, List.range'_succ, ih, hp]

/-- Least prime strictly above a; the default is only used outside the proved
Bertrand domain. For a≥2 the proved answer is always found before 2a. -/
def primeAbove (a : Nat) : Nat :=
  (firstWithin (fun q => decide q.Prime) (a+1) (a-1)).getD 0

theorem primeAbove_found (a : Nat) (ha : 2 ≤ a) :
    firstWithin (fun q => decide q.Prime) (a+1) (a-1) = some (leastPrimeAbove a) := by
  rw [firstWithin_eq_find, List.find?_range'_eq_some]
  refine ⟨by simp [leastPrimeAbove_prime], ?_, ?_⟩
  · have hlo := lt_leastPrimeAbove a
    have hhi := leastPrimeAbove_lt_twice a ha
    simp only [List.mem_range'_1]
    omega
  · intro q hstart hlt
    have hnot : ¬ q.Prime := by
      intro hprime
      have hmin := leastPrimeAbove_le a q hprime (by omega)
      omega
    simp [hnot]

theorem primeAbove_eq (a : Nat) (ha : 2 ≤ a) : primeAbove a = leastPrimeAbove a := by
  rw [primeAbove, primeAbove_found a ha]
  rfl

/-- Test each allowed positive exponent, including 256 itself. -/
def order512 (q : Nat) : Nat :=
  (firstWithin (fun e => decide ((q : ZMod 512)^e = 1)) 1 256).getD 0

theorem order512_sourcePrime (N : Nat) (hN : 16 ≤ N) :
    order512 (sourcePrime N) = sourceOrder N hN := by
  have hmin := sourceOrder_is_minimum N hN
  have hmax := sourceOrder_le_256 N hN
  have hfound : firstWithin (fun e => decide ((sourcePrime N : ZMod 512)^e = 1)) 1 256 =
      some (sourceOrder N hN) := by
    rw [firstWithin_eq_find, List.find?_range'_eq_some]
    refine ⟨by simp [hmin.2.1], ?_, ?_⟩
    · simp only [List.mem_range'_1]
      omega
    · intro e he hlt
      have hnot : ¬ (sourcePrime N : ZMod 512)^e = 1 := by
        intro hpow
        have hh := hmin.2.2 e (by omega) hpow
        omega
      simp [hnot]
  rw [order512, hfound]
  rfl

/-- Fully executable original generator, with no real-valued operations. -/
def sourceParameters (N : Nat) : SourceParameters :=
  let q := primeAbove (16*(512*N^2)^2)
  ⟨N,q,order512 q⟩

/-- Exact original q, actual multiplicative order, and all derived fields. -/
theorem sourceParameters_eq (N : Nat) (hN : 16 ≤ N) :
    sourceParameters N = generatedSourceParameters N hN := by
  have ht : 2 ≤ 16*(512*N^2)^2 := by
    have hn : 0 < N := by omega
    have hh : 0 < (512*N^2)^2 := by positivity
    omega
  unfold sourceParameters
  rw [primeAbove_eq _ ht]
  change ({ N := N, q := sourcePrime N, f := order512 (sourcePrime N) } : SourceParameters) = _
  rw [order512_sourcePrime N hN]
  rfl

/-- Executable full raw source checker with the exact generated parameters. -/
def sourceVerifier (N : Nat) (S : Fin (N^2) → Fin (N^2) → Int)
    (word : List Bool) : Bool :=
  SourceEncoding.rawSourceVerifier (d := 256) (sourceParameters N).radius (sourceParameters N).scale S (word.map SourceEncoding.boolToBit)

theorem sourceVerifier_eq (N : Nat) (hN : 16 ≤ N)
    (S : Fin (N^2) → Fin (N^2) → Int) (word : List Bool) :
    sourceVerifier N S word = SourceEncoding.rawSourceVerifier (d := 256)
      (generatedSourceParameters N hN).radius (generatedSourceParameters N hN).scale
      S (word.map SourceEncoding.boolToBit) := by
  unfold sourceVerifier
  rw [sourceParameters_eq N hN]

theorem prime_search_fuel (a : Nat) : a - 1 ≤ a := Nat.sub_le _ _

/-- The order search has a parameter-independent 256-step limit. -/
theorem order_search_fuel : (List.range' 1 256).length = 256 := by simp

end NuSeal.ParameterExecution
