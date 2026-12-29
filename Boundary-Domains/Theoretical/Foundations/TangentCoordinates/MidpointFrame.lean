import Theoretical.Foundations.TangentCoordinates.CenterFrame

/-! # Swapping the forms reverses the sign in coordinates centered on their sum -/

noncomputable section
namespace BoundaryDomains.Forms

open RankCost Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d : ℕ} {A B C D : Sq d}

theorem midpoint_coordinates (ha : A.PosDef) (hb : B.PosDef) :
    let D := (frameRoot (A+B))⁻¹
    let V := frameRoot A * D * (frameRoot (pull D A))⁻¹
    Vᴴ*V = 1 ∧ V*Vᴴ = 1 ∧ pull V (relativeTangent A B) = pull D (B-A) := by
  intro D V
  obtain ⟨_,hd,he⟩ := sqrt_frame (ha.add hb)
  obtain ⟨hv,hw,hc⟩ := tangent_coordinates ha hd
  have hs : pull D A + pull D B = 1 := by rw [← pull_add]; exact he
  have hp := pull_positive hd ha
  refine ⟨hv,hw,(hc B).trans ?_⟩
  change relativeTangent (pull D A) (pull D B) = pull D (B-A)
  rw [relativeTangent,hs,inv_one,Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self _ hp.posSemidef.nonneg,pull_sub,← hs]
  abel

theorem swap_tangent_sign (ha : A.PosDef) (hb : B.PosDef) :
    ∃ V W : Sq d, Vᴴ*V = 1 ∧ Wᴴ*W = 1 ∧
      pull V (relativeTangent A B) = -pull W (relativeTangent B A) := by
  obtain ⟨hv,_,hh⟩ := midpoint_coordinates ha hb
  obtain ⟨hw,_,hw'⟩ := midpoint_coordinates hb ha
  refine ⟨_,_,hv,hw,hh.trans ?_⟩
  rw [hw',add_comm B A,pull_sub,pull_sub,neg_sub]

end BoundaryDomains.Forms
