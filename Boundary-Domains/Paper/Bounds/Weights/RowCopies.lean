import Statement.Bounds.Sparse.WeightData
import Paper.Bounds.Sparse.ClusterBuild
import Theoretical.Bounds.Weights.WeightedPorts

/-! # Active rows, empty rows and the sparse internal graphs -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open Matrix Finset Worst
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k r m n : ℕ} {K : Type} [RCLike K] {B : Block ℝ k k} {d ε t A : ℝ}
  {w : Fin k → Fin k → ℕ} {T : Fin k → Finset (CopyIndex k × CopyIndex k)}

theorem off_weights (B : Block ℝ k k) (hi : ∀ i j, ∃ n : ℕ, (n:ℝ) = B i j) :
    ∃ w : Fin k → Fin k → ℕ, ∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0) := by
  choose g hg using hi
  refine ⟨fun i j => if i = j then 0 else g i j,fun i j => ?_⟩
  by_cases h : i = j
  · simp [h]
  · simp [h,hg]

theorem symm_weights (hb : B.PosSemidef)
    (hw : ∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0)) :
    (∀ i, w i i = 0) ∧ ∀ i j, w i j = w j i := by
  refine ⟨fun i => ?_,fun i j => ?_⟩
  · apply Nat.cast_injective (R := ℝ)
    simp [hw]
  · by_cases h : i = j
    · rw [h]
    apply Nat.cast_injective (R := ℝ)
    simpa [hw,h,Ne.symm h] using (hb.isHermitian.apply i j).symm

theorem row_count (w : Fin k → Fin k → ℕ) (i : Fin k) :
    (row w i).card = max 1 (copies w i).card := by
  rcases (copies w i).eq_empty_or_nonempty with h|h
  · simp [row,h]
  · simp [row,h]

theorem label_count (w : Fin k → Fin k → ℕ) :
    (labels w).card = ∑ i, max 1 (copies w i).card := by
  simp [labels,card_sigma,row_count]

theorem row_nonempty (w : Fin k → Fin k → ℕ) (i : Fin k) : (row w i).Nonempty := by
  rw [← card_pos,row_count]
  omega

theorem in_row {i : Fin k} {a : CopyIndex k} (ha : a ∈ copies w i) : a ∈ row w i := by
  rw [row,ite_eq_left (show (copies w i).Nonempty from ⟨_,ha⟩)]
  exact ha

theorem in_labels {i : Fin k} {a : CopyIndex k} (ha : a ∈ copies w i) :
    (⟨i,a⟩ : Label k) ∈ labels w := by
  exact mem_sigma.mpr ⟨mem_univ _,in_row ha⟩

/-- Each unordered edge has a single orientation. -/
theorem internal_oriented (w : Fin k → Fin k → ℕ) :
    ∃ T : Fin k → Finset (CopyIndex k × CopyIndex k),
      (∀ i e, e ∈ T i → e.1 ≠ e.2) ∧
      (∀ i e, e ∈ T i → e.swap ∉ T i) ∧
      (∀ i, Expansion (copies w i) (T i) (1/10) 20) := by
  let f := fun a : CopyIndex k => toLex (a.1,a.2)
  have hf : Function.Injective f := by
    intro a b h
    have ht := toLex.injective h
    exact Sigma.ext (congrArg Prod.fst ht) (heq_of_eq (congrArg Prod.snd ht))
  let _ : LinearOrder (CopyIndex k) := LinearOrder.lift' f hf
  choose T ht hx using (fun i : Fin k => Expanders.on_subset (copies w i))
  refine ⟨T,fun i e h => (ht i e h).ne,?_,hx⟩
  exact fun i e h he => lt_asymm (ht i e h) (ht i e.swap he)

end BoundaryDomains.Bounds.Weighted
