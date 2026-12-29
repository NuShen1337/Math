import Theoretical.Inverse.FieldBalance.FieldCoordinates
import Theoretical.Inverse.FieldBalance.FieldPartition
import Theoretical.Inverse.Balance.EqualAxes

/-! # Balancing the original spaces before choosing amplified coordinates -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Factor Gauge

theorem balanced_field {T : Table Axis (11*m)} (h : Clique T)
    (hf : ∀ i, Entries F (T i)) :
    ∃ Z : Axes (11*m*copies F) (m*copies F), Orthogonal Z ∧
      (∀ i, Entries F (Z i)) ∧ ∀ (a : Allowance) (i : Axis),
      |((amplify (copies F) (T i)).rank:ℝ) - (m*copies F:ℕ)| ≤ 2*a.charge 25670 →
        Near a 102680 (spaces Z i) (amplify (copies F) (T i)) := by
  obtain ⟨A,ha,haf,ht,hr⟩ := trim_field_axes h hf m
  obtain ⟨S,hs,hsf,hsa,hsr⟩ :=
    fill_field_axes ha haf (fun i => (hr i).le.trans (min_le_left _ _))
  obtain ⟨Z,hz,hzf,he⟩ := field_coordinates hs hsf hsr
  let k := copies F
  refine ⟨Z,hz,hzf,fun a i hi => ?_⟩
  rw [he]
  have hd := abs_le.mp (hi.trans (double_charge a))
  have hg : 0 ≤ a.charge 51340 := (abs_nonneg _).trans (hi.trans (double_charge a))
  have hh : ((amplify k (A i)).rank:ℝ) =
      min ((m*k:ℕ):ℝ) (amplify k (T i)).rank := by
    rw [amplify_rank k (ha.proj _),amplify_rank k (h.proj _),hr,← Nat.cast_min]
    rcases le_total m (T i).rank with hle|hle
    · rw [min_eq_left hle,min_eq_left (Nat.mul_le_mul_right k hle)]
    · rw [min_eq_right hle,min_eq_right (Nat.mul_le_mul_right k hle)]
  have h₁ : Near a 51340 (amplify k (S i)) (amplify k (A i)) := by
    apply Near.nested ((amplified_clique hs k).proj i) ((amplified_clique ha k).proj i)
      (by rw [← amplify_mul,hsa])
    rw [amplify_rank k (hs.proj _),hsr,hh,← min_add_add_right]
    apply le_min <;> linarith
  have h₂ : Near a 51340 (amplify k (T i)) (amplify k (A i)) := by
    apply Near.nested ((amplified_clique h k).proj i) ((amplified_clique ha k).proj i)
      (by rw [← amplify_mul,ht])
    rw [hh,← min_add_add_right]
    apply le_min <;> linarith
  exact h₁.trans h₂.rev

end BoundaryDomains.Compiler
