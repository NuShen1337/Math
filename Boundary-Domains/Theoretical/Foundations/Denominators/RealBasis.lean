import Theoretical.Foundations.Reader.AxisBases
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # A real orthonormal basis for a real-valued complex projection -/

noncomputable section
namespace BoundaryDomains.GridCost

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d r m n b N : ℕ} {A B : Block ℂ d r} {P Q : Square d}
variable {V : Type*} {E : V → V → Prop} {η z τ : ℝ}

theorem embed_star (A : Block ℝ d r) :
    Aᴴ.map Complex.ofRealHom = (A.map Complex.ofRealHom)ᴴ := by
  apply Matrix.conjTranspose_map
  intro x
  simp

theorem real_basis (hp : IsProjection P) (hf : Entries .real P) :
    ∃ A : Block ℂ d P.rank, Entries .real A ∧ Aᴴ*A=1 ∧ A*Aᴴ=P := by
  let T : Block ℝ d d := P.map Complex.re
  have ht : T.map Complex.ofRealHom = P := by
    ext i j
    have h : (P i j).im = 0 := hf i j
    exact Complex.ext rfl (by simp [T,h])
  have hi : Function.Injective (Complex.ofRealHom : ℝ → ℂ) := Complex.ofReal_injective
  have hs : IsProjection T := by
    constructor
    · apply Matrix.map_injective hi
      dsimp only
      rw [embed_star,ht,hp.hermitian]
    · apply Matrix.map_injective hi
      dsimp only
      rw [Matrix.map_mul,ht,hp.idem]
  have hr : T.rank = P.rank := by
    apply Nat.cast_injective (R := ℂ)
    have hh := congrArg Complex.ofRealHom hs.trace_eq_rank
    rw [map_natCast] at hh
    rw [← hh,← hp.trace_eq_rank,← ht]
    simp [Matrix.trace,Matrix.diag]
  have he := hs.basis
  rw [hr] at he
  obtain ⟨A,ha,hb⟩ := he
  refine ⟨A.map Complex.ofRealHom,fun _ _ => Complex.ofReal_im _,?_,?_⟩
  · rw [← embed_star,← Matrix.map_mul,ha,Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← embed_star,← Matrix.map_mul,hb,ht]

end BoundaryDomains.GridCost
