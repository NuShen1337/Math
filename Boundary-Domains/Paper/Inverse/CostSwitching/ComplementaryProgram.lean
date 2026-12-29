import Paper.Inverse.CostSwitching.ComplementaryBranch
import Paper.Inverse.Cubic.CubicConversion
import Paper.Inverse.Assembly.Transfer

/-! # Complementary gaps on a connected cubic graph of prescribed girth -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock Factor
open scoped Classical

variable {V W U : Type} [Fintype V] [Fintype W] [Fintype U]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k M : ℕ}

variable {J A I B : Type} [Fintype J] [Fintype I]

theorem complementary_program (siegel : SiegelFourSquares) (P : J → Expr A)
    (hu : ∀ F : Coeff, best F P 0 = u) (h₂ : 2 ≤ u) (h₃ : u < 3) (r : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (A : SimpleGraph Y) (M : ℕ),
      A.Connected ∧ A.IsRegularOfDegree 3 ∧ r ≤ A.girth ∧
      (∀ d : ℕ, 0 < d → optimum .rational A.Adj d 0 = M) ∧
      strict .complex A.Adj = M+4-u ∧ soft .complex A.Adj = M+4 := by
  let L : Curve := ⟨2,1,one_pos,by decide⟩
  obtain ⟨V,i,G,q,hg⟩ := quartic_layer siegel L
  obtain ⟨W,j,H,k,hh⟩ := limiting_layer siegel L P hu
  have hs := hg.add hh
  simp only [zero_add,add_zero] at hs
  obtain ⟨hr,hc,ht⟩ := complementary_branch hs h₂ h₃
  let D := graphJoin (G ⊕g H) (Clip.isolated (q+k-4))
  obtain ⟨Y,y,T,t,B,s,hx,hd,hy,hf,hw⟩ := Cubic.cubic_conversion D (le_max_left 3 r)
  refine ⟨Y,y,T,q+k-4+t,hx,hd,(le_max_right _ _).trans hy,?_,?_,?_⟩
  · intro d hd'
    rw [hw _ _ hd',Nat.cast_add]
    unfold D
    rw [hr d hd',add_comm]
  · rw [hf.strict_eq,Nat.cast_add]
    unfold D
    rw [hc]
    ring
  · rw [hf.soft_eq,Nat.cast_add]
    unfold D
    rw [ht]
    ring

end BoundaryDomains.Joint
