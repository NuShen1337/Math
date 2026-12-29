import Theoretical.Inverse.Averages.MeanBuild
import Theoretical.Inverse.FieldCounts.FieldRepeat
import Statement.Inverse.AverageOrders.MultiplierData
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # A common amplification for every node of an averaging tree -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Factor
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d k : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

theorem atom_entries (hx : Feasible F X) (a : Atom V) : Entries F (a.read X) := by
  induction a with
  | one => rw [atom_one]; exact Entries.one _
  | var i => exact (hx i).2
  | rev i => exact Entries.star (hx i).2
  | neg a h => rw [atom_neg]; exact h.neg

theorem half_entries {A B : Square d} (ha : Entries F A) (hb : Entries F B) :
    Entries F (half A B) := by
  exact (ha.add hb).smul (Coeff.inv (by simpa using F.rational_scalar 2))

theorem tree_entries (hx : Feasible F X) (r : Tree V) : Entries F (r.value X) := by
  induction r with
  | leaf p => exact half_entries (atom_entries hx _) (atom_entries hx _)
  | node _ _ ha hb => exact half_entries ha hb

theorem repeat_scalar_mul (k : ℕ) (z : ℂ) (A : Square d) :
    amplify k (z • A) = z • amplify k A := by
  rw [← repeat_eq,← repeat_eq]
  ext i j
  obtain ⟨⟨i,s⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j,t⟩,rfl⟩ := finProdFinEquiv.surjective j
  simp only [repeat_entry,Matrix.smul_apply]
  split <;> simp

theorem tree_repeat (k : ℕ) (X : Table V d) (r : Tree V) :
    r.value (fun v => amplify k (X v)) = amplify k (r.value X) := by
  induction r with
  | leaf p =>
    rw [Tree.value,Tree.value,midpoint,midpoint]
    simp only [Atom.read,amplified_eval,repeat_scalar_mul,map_add]
  | node _ _ ha hb =>
    rw [Tree.value,Tree.value,ha,hb,repeat_scalar_mul,map_add]

theorem field_midpoint {A : Square d} (hf : AverageOrder F k)
    (hd : 0 < d) (hc : Entries F A) (ha : ‖A‖ ≤ 1) :
    ∃ T : Table Bool (d*k), Feasible F T ∧ half (T false) (T true) = amplify k A := by
  obtain ⟨U,W,hu,hw,h⟩ := hf d hd A hc ha
  refine ⟨fun b => if b then W.val else U.val,?_,?_⟩
  · rintro (_|_)
    · exact ⟨U.property,hu⟩
    · exact ⟨W.property,hw⟩
  · change (2:ℂ)⁻¹ • (U.val + W.val) = _
    rw [h,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0),repeat_eq]

end BoundaryDomains.Short
