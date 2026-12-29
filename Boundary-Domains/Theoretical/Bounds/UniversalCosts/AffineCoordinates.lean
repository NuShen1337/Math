import Statement.Bounds.Geometry.WorstData
import Theoretical.Foundations.Costs.SupportBasis

/-! # An orthonormal affine chart through one of the points -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V K : Type} [RCLike K] {s Δ d m n R : ℕ} {r : V → ℕ} {ε Φ : ℝ}

theorem affine_chart [Fintype V] (X : V → Block ℝ d 1) :
    ∃ (m : ℕ) (U : Block ℝ d m) (b : Block ℝ d 1) (Y : V → Block ℝ m 1),
      m ≤ Fintype.card V - 1 ∧ Uᴴ * U = 1 ∧ ∀ v, X v = U * Y v + b := by
  cases isEmpty_or_nonempty V with
  | inl h =>
    refine ⟨0,0,0,fun _ => 0,Nat.zero_le _,?_,fun v => (h.false v).elim⟩
    ext i
    exact i.elim0
  | inr h =>
    obtain ⟨v₀⟩ := h
    let I := univ.erase v₀
    let f : I → EuclideanSpace ℝ (Fin d) :=
      fun v => WithLp.toLp 2 ((X v - X v₀).col 0)
    let E := Submodule.span ℝ (Set.range f)
    have hdim : Module.finrank ℝ E ≤ Fintype.card V - 1 := by
      refine (finrank_range_le_card f).trans ?_
      rw [Fintype.card_coe,show I.card = Fintype.card V - 1 by
        rw [show I = univ.erase v₀ from rfl,card_erase_of_mem (mem_univ _),card_univ]]
    obtain ⟨U,hu,_,hU⟩ := subspace_columns E
    have hmem (v : V) : WithLp.toLp 2 ((X v - X v₀).col 0) ∈ E := by
      by_cases e : v = v₀
      · subst v
        rw [sub_self]
        exact E.zero_mem
      · exact Submodule.subset_span ⟨⟨v,mem_erase.mpr ⟨e,mem_univ v⟩⟩,rfl⟩
    choose c hc using fun v => hU _ (hmem v)
    refine ⟨_,U,X v₀,fun v => Matrix.of fun i _ => c v i,hdim,hu,fun v => ?_⟩
    apply sub_eq_iff_eq_add.mp
    ext i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact (congrFun (hc v) i).symm

theorem affine_distances {X : V → Block ℝ d 1} {Y : V → Block ℝ m 1}
    {U : Block ℝ d m} {b : Block ℝ d 1} (hu : Uᴴ * U = 1)
    (h : ∀ v, X v = U * Y v + b) (u v : V) :
    energy (Y u - Y v) = energy (X u - X v) := by
  rw [h u,h v,add_sub_add_right_eq_sub,← Matrix.mul_sub]
  unfold energy pair
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul]

end BoundaryDomains.Bounds.Worst
