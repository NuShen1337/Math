import Statement.Bounds.Calibration.StarData

/-! # The number of occupied components is exactly the squared column scale -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

variable {S : Script I L K} {M : Meters I L s} {j : K}

theorem shape_root (S : Script I L K) (M : Meters I L s) (j : K) :
    shape S M j (some (S.root j)) = 1 := by
  simp [shape]

theorem shape_blank {i : I} (h : i ≠ S.root j) (hb : S.branch j i = none) :
    shape S M j (some i) = 0 := by
  simp [shape,Ne.symm h,hb]

theorem shape_branch {i : I} (h : S.root j ≠ i)
    {a : L} {σ : Bool} (hb : S.branch j i = some (σ,a)) :
    shape S M j (some i) = Reader.flip σ (M (arc h) a) := by
  simp [shape,h,hb]

theorem active_count [Fintype I] (S : Script I L K) (j : K) :
    0 < lengthOf S j := by
  unfold lengthOf
  omega

theorem flip_star {A : Square s} (ha : A ∈ unitary (Square s)) (σ : Bool) :
    (Reader.flip σ A)ᴴ * Reader.flip σ A = 1 := by
  cases σ <;> simp [Reader.flip,show Aᴴ * A = 1 from ha.1]

theorem shape_gram (hm : ∀ a l, M a l ∈ unitary (Square s)) (j : K) (i : I) :
    (shape S M j (some i))ᴴ * shape S M j (some i) =
      (if S.root j = i then 1 else 0) +
        ((if S.branch j i = none then 0 else 1 : ℕ) : ℂ) • (1 : Square s) := by
  by_cases h : S.root j = i
  · subst i
    simp [shape_root,S.clear]
  · rw [ite_eq_right h,zero_add]
    cases hb : S.branch j i with
    | none => simp [shape_blank (S := S) (Ne.symm h) hb]
    | some p =>
      obtain ⟨σ,a⟩ := p
      rw [shape_branch h hb,flip_star (hm _ _)]
      simp

end BoundaryDomains.Bounds.Panels
