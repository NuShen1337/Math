import Statement.Bounds.SharpCharge.PairedTarget

/-! # The actual source and target spaces of the retained edge maps -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix
open scoped Matrix Classical

variable {V : Type} {d n : ℕ}

/-- The off-corner summand, including the two mixed blocks. -/
def outerSpace (U : Block ℂ d n) : Submodule ℝ (Herm d) :=
  (LinearMap.range (cornerCode U))ᗮ

/-- Both edge directions are present, and the reverse block is the adjoint. -/
def pairedSpace (E : V → V → Prop) (r : V → ℕ) : Submodule ℝ (EdgeSpace r) where
  carrier := {x |
    (∀ i j, ¬ E i j → ∀ a b, x ⟨i,j,a,b⟩ = 0) ∧
    (∀ i j a b, x ⟨j,i,b,a⟩ = star (x ⟨i,j,a,b⟩))}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    constructor
    · intro i j he a b
      simp [hx i j he,hy i j he]
    intro i j a b
    change x ⟨j,i,b,a⟩ + y ⟨j,i,b,a⟩ = star (x ⟨i,j,a,b⟩ + y ⟨i,j,a,b⟩)
    rw [hx',hy',star_add]
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    constructor
    · intro i j he a b
      simp [hx i j he]
    intro i j a b
    change c • x ⟨j,i,b,a⟩ = star (c • x ⟨i,j,a,b⟩)
    rw [hx',star_smul,star_trivial c]

end BoundaryDomains.Bounds.Budget
