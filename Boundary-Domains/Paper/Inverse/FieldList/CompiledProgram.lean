import Paper.Inverse.FieldList.FieldEnd

/-! # II.7.1. The complex interval and both rational estimates on the same simple graph -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader Program Factor Short
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable [Fintype J]

theorem compiled_program (siegel : SiegelFourSquares) (f : J → Expr V) :
    ∃ p : Fin (rows f).length → Row (Wires f), ∃ H : SimpleGraph (Sharp p (2^240)),
    ∃ K ρ : ℝ, 1 ≤ K ∧ 0 < ρ ∧
      (∀ m, 0 < m → ∀ z : ℝ, 0 ≤ z → z ≤ ρ →
        price .complex f m (K*z) ≤ (quota p (2^240):ℝ) - optimum .complex H.Adj (11*m) z ∧
        (quota p (2^240):ℝ) - optimum .complex H.Adj (11*m) z ≤ price .complex f m (z/K)) ∧
      strict .rational H.Adj ≤ (quota p (2^240):ℝ) - best .rational f 0 ∧
      ∀ m, 0 < m → (quota p (2^240):ℝ) - optimum .rational H.Adj (88*m) 0 ≤
        price .rational f m 0 := by
  obtain ⟨p,hp⟩ := short_rows f
  obtain ⟨H,he⟩ := sharp_simple p (2^240)
  obtain ⟨_,hw,hs⟩ := strict_long siegel f p hp H he .rational
  refine ⟨p,H,factor f*2^107,1/2^102,compiler_factor f,by norm_num,?_,by linarith,?_⟩
  · intro m hm z hz ht
    rw [he]
    exact compile_complex f p (fun j => hp j) hm hz ht
  · intro m hm
    rw [show 88*m = 11*(m*multiplier .rational) by rw [multiplier]; omega]
    exact hw m hm

end BoundaryDomains.Compiler
