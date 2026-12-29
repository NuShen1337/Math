import Theoretical.Inverse.Averages.Changes
import Theoretical.Inverse.Averages.RunTotal

/-! # Collapsing pure intervals preserves the average -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

theorem compact_pure (X : Table V d) (n : ℕ) (L : List (Duo V)) (h : L.length = 2^n)
    (hc : changes L = 0) :
    (2:ℂ)^n • midpoint (L.headD blank) X = sumPairs X L := by
  cases L with
  | nil => exact False.elim ((pow_ne_zero n (by decide : (2:ℕ) ≠ 0)) h.symm)
  | cons a l =>
    change (2:ℂ)^n • midpoint a X = _
    have e := constant_run a l hc
    rw [h] at e
    rw [e,sumPairs_replicate,Nat.cast_pow,Nat.cast_ofNat]

theorem compact_value (X : Table V d) (n : ℕ) (L : List (Duo V)) (h : L.length = 2^n) :
    (2:ℂ)^n • (compactTree n L).value X = sumPairs X L := by
  induction n generalizing L with
  | zero =>
    have e : L.length = 1 := h
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp e
    exact compact_pure X 0 [a] h rfl
  | succ n ih =>
    rw [compactTree]
    split
    · exact compact_pure X (n+1) L h (by assumption)
    · have e : L.length = 2^n+2^n := by rw [h,pow_succ,mul_two]
      have hl : (L.take (2^n)).length = 2^n := by rw [List.length_take,e,min_eq_left (by omega)]
      have hr : (L.drop (2^n)).length = 2^n := by rw [List.length_drop,e,Nat.add_sub_cancel]
      rw [Tree.value,smul_smul,pow_succ,mul_assoc,mul_inv_cancel₀ (by norm_num : (2:ℂ) ≠ 0),
        mul_one,smul_add,ih _ hl,ih _ hr,← sumPairs_append,List.take_append_drop]

theorem balanced_value [Fintype I] [IndexOrder I] (X : Table V d) (m : I → ℕ) (p : I → Duo V) :
    (2:ℂ)^depth m • (balanced m p).value X = ∑ i, (m i:ℂ) • midpoint (p i) X := by
  rw [balanced,compact_value X _ _ (padded_length m p),padded_total]

end BoundaryDomains.Short
