import Theoretical.Compiler.CompilerParameters

/-! # Executable selection of the same generated prime

An explicit bounded scan replaces the noncomputable least-prime choice with
an extensionally equal algorithm. The checked cost is a bound on candidate
tests; this file does not assert a machine-level bit-complexity theorem.
-/
namespace NuSeal

/-- Return the candidate and the number of primality tests performed. The
zero-fuel branch is total but proved unreachable before finding the target. -/
def primeScan (a start fuel : Nat) : Nat × Nat :=
  match fuel with
  | 0 => (start, 0)
  | fuel + 1 =>
      if a < start ∧ start.Prime then (start, 1)
      else
        let result := primeScan a (start + 1) fuel
        (result.1, result.2 + 1)

theorem primeScan_tests_le (a start fuel : Nat) : (primeScan a start fuel).2 ≤ fuel := by
  induction fuel generalizing start with
  | zero => simp [primeScan]
  | succ fuel ih =>
    simp only [primeScan]
    split
    · omega
    · have := ih (start + 1)
      omega

theorem primeScan_eq_minimum (a q fuel start : Nat)
    (hq : a < q ∧ q.Prime)
    (hmin : ∀ k, a < k → k.Prime → q ≤ k)
    (hstart : start ≤ q) (hroom : q < start + fuel) :
    (primeScan a start fuel).1 = q := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    simp only [primeScan]
    split
    · rename_i h
      have := hmin start h.1 h.2
      omega
    · rename_i h
      have hne : start ≠ q := by
        intro heq
        subst start
        exact h hq
      exact ih (start + 1) (by omega) (by omega)

theorem leastPrimeAbove_lt_scan_bound (a : Nat) : leastPrimeAbove a < 2 * max 2 a := by
  by_cases ha : 2 ≤ a
  · simpa only [max_eq_right ha] using leastPrimeAbove_lt_twice a ha
  · have h := leastPrimeAbove_le a 2 Nat.prime_two (by omega)
    have hm : max 2 a = 2 := max_eq_left (by omega)
    omega

def executablePrimeAbove (a : Nat) : Nat := (primeScan a 0 (2 * max 2 a)).1

theorem executablePrimeAbove_eq (a : Nat) : executablePrimeAbove a = leastPrimeAbove a := by
  apply primeScan_eq_minimum a (leastPrimeAbove a) (2 * max 2 a) 0
  · exact ⟨lt_leastPrimeAbove a, leastPrimeAbove_prime a⟩
  · intro k hak hk
    exact leastPrimeAbove_le a k hk hak
  · omega
  · simpa only [Nat.zero_add] using leastPrimeAbove_lt_scan_bound a

def Compiler.Parameters.executableQ (p : Compiler.Parameters) : Nat :=
  executablePrimeAbove (16 * p.n ^ 2)

theorem Compiler.Parameters.executableQ_eq (p : Compiler.Parameters) : p.executableQ = p.q :=
  executablePrimeAbove_eq _

theorem executablePrimeAbove_small_checks :
    [executablePrimeAbove 0, executablePrimeAbove 1, executablePrimeAbove 2,
     executablePrimeAbove 10, executablePrimeAbove 100] = [2,2,3,11,101] := by decide

end NuSeal
