import Theoretical.Bounds.CongruenceSeries.SpecialLetters
import Theoretical.Bounds.Panel.PanelAmplify

/-! # Real representatives for orthogonal letters -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem real_rep (hm : Entries .real M) : embedReal (M.map Complex.re) = M := by
  ext i j
  apply Complex.ext
  · rfl
  · exact (show (M i j).im = 0 from hm i j).symm

theorem real_orthogonal (hm : Entries .real M) (hu : M ∈ unitary (Square s)) :
    (M.map Complex.re)ᵀ * (M.map Complex.re) = 1 := by
  apply embed_inj
  rw [embed_product,← embed_star,real_rep hm,embed_one]
  exact hu.1

theorem real_det (hm : Entries .real M) : ((M.map Complex.re).det : ℂ) = M.det := by
  have he := Complex.ofRealHom.map_det (M.map Complex.re)
  change ((M.map Complex.re).det : ℂ) = (embedReal (M.map Complex.re)).det at he
  rw [he,real_rep hm]

end BoundaryDomains.Bounds.Capacity
