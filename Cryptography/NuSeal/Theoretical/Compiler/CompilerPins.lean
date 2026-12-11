import Theoretical.Compiler.CompilerNorm
import MathlibImports

/-!
# Original base-four norm-filling pins

One coordinate `2^j` is emitted for every unit in base-four digit `j`.
This is the original square-radius compiler, not the later fixed-modulus route.
-/
namespace NuSeal.Compiler
open scoped BigOperators

/-- Least-significant base-four digit first. Doubling on recursion implements
exactly the original powers `2^j`, with repeated coordinates for digits 2 and 3. -/
def pinList (R : Nat) : List Nat :=
  if h : R = 0 then [] else
    List.replicate (R % 4) 1 ++ (pinList (R / 4)).map (fun a => 2 * a)
termination_by R
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def pinSquares (pins : List Nat) : Nat := (pins.map (fun a => a ^ 2)).sum

theorem pinSquares_append (a b : List Nat) :
    pinSquares (a ++ b) = pinSquares a + pinSquares b := by
  simp [pinSquares]

theorem pinSquares_replicate (n : Nat) : pinSquares (List.replicate n 1) = n := by
  simp [pinSquares]

theorem pinSquares_double (a : List Nat) :
    pinSquares (a.map (fun x => 2 * x)) = 4 * pinSquares a := by
  induction a with
  | nil => simp [pinSquares]
  | cons x xs ih =>
    simp only [List.map_cons, pinSquares, List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem pinList_exact (R : Nat) : pinSquares (pinList R) = R := by
  induction R using Nat.strong_induction_on with
  | h R ih =>
    rw [pinList]
    split_ifs with hR
    · subst R
      simp [pinSquares]
    · rw [pinSquares_append, pinSquares_replicate, pinSquares_double,
        ih (R / 4) (Nat.div_lt_self (Nat.pos_of_ne_zero hR) (by decide))]
      omega

theorem pinList_positive (R : Nat) : ∀ p ∈ pinList R, 0 < p := by
  induction R using Nat.strong_induction_on with
  | h R ih =>
    rw [pinList]
    split_ifs with hR
    · simp
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · have : p = 1 := List.eq_of_mem_replicate hp
        omega
      · rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
        have hxpos := ih (R / 4) (Nat.div_lt_self (Nat.pos_of_ne_zero hR) (by decide)) x hx
        omega

theorem pinList_power_of_two (R : Nat) : ∀ p ∈ pinList R, ∃ j : Nat, p = 2 ^ j := by
  induction R using Nat.strong_induction_on with
  | h R ih =>
    rw [pinList]
    split_ifs with hR
    · simp
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · have : p = 1 := List.eq_of_mem_replicate hp
        exact ⟨0, by simpa using this⟩
      · rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
        obtain ⟨j, hj⟩ := ih (R / 4)
          (Nat.div_lt_self (Nat.pos_of_ne_zero hR) (by decide)) x hx
        exact ⟨j + 1, by simp [hj, pow_succ, Nat.mul_comm]⟩

theorem pinList_length_le (R h : Nat) (hR : R < 4 ^ h) :
    (pinList R).length ≤ 3 * h := by
  induction h generalizing R with
  | zero =>
    have hzero : R = 0 := by simpa using hR
    subst R
    rw [pinList]
    simp
  | succ h ih =>
    rw [pinList]
    split_ifs with hzero
    · simp
    · have hdiv : R / 4 < 4 ^ h := by
        have hp : 0 < 4 ^ h := Nat.pow_pos (by decide)
        have hb : R < 4 ^ h * 4 := by simpa [pow_succ] using hR
        omega
      have hc := ih (R / 4) hdiv
      have hm : R % 4 < 4 := Nat.mod_lt _ (by decide)
      simp only [List.length_append, List.length_replicate, List.length_map]
      omega

/-- Explicit pin profile indexed by the emitted coordinates. -/
def pinProfile (R : Nat) (i : Fin (pinList R).length) : Int :=
  ((pinList R).get i : Int)


theorem pinProfile_energy (R : Nat) : energy (pinProfile R) = (R : Int) := by
  have h := pinList_exact R
  have hs : (∑ i : Fin (pinList R).length, ((pinList R).get i) ^ 2) = R := by
    simpa [pinSquares] using (Fin.sum_univ_fun_getElem (pinList R) (fun a => a ^ 2)).trans h
  unfold energy pinProfile
  exact_mod_cast hs

/-- The generated pins, not an assumed profile, fill a nonnegative remainder. -/
theorem generated_pin_budget (B t : Nat) (ht : t ≤ B ^ 2) :
    energy (pinProfile (B ^ 2 - t)) + (t : Int) = (B : Int) ^ 2 := by
  rw [pinProfile_energy]
  exact_mod_cast Nat.sub_add_cancel ht

theorem pinProfile_abs_le (B t : Nat) (i : Fin (pinList (B ^ 2 - t)).length) :
    |pinProfile (B ^ 2 - t) i| ≤ (B : Int) := by
  have h := energy_coordinate_le (pinProfile (B ^ 2 - t)) i
  rw [pinProfile_energy] at h
  have hrem : ((B ^ 2 - t : Nat) : Int) ≤ (B : Int) ^ 2 := by
    exact_mod_cast Nat.sub_le (B ^ 2) t
  have hB : (0 : Int) ≤ B := Int.natCast_nonneg _
  nlinarith [sq_abs (pinProfile (B ^ 2 - t) i),
    abs_nonneg (pinProfile (B ^ 2 - t) i)]

end NuSeal.Compiler
