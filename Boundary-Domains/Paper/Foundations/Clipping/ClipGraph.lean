import Theoretical.Foundations.Clipping.ChooseOffset
import Paper.Foundations.Clipping.RationalShift
import Paper.Foundations.Clipping.IsolatedBranch

/-! # Volume I, Lemma 29.2. Clipping at a rational target -/

noncomputable section
namespace BoundaryDomains.Clip

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U : Type} {G : SimpleGraph V} {H : SimpleGraph W} {F : Coeff}
variable {k m n d s B : ℕ} {z t : ℝ}

variable [Fintype V] [Fintype W]

theorem clipping (h : unitValues G B) (T : SimpleGraph W)
    (q η : ℚ) (_hs : 1 ≤ s) (p : ℤ) (hp : (s:ℚ)*q = p) (hη : 0 ≤ η) :
    ∃ (U : Type) (_ : Fintype U) (H : SimpleGraph U) (k m : ℕ),
      1 ≤ k ∧ 1 ≤ m ∧ Fintype.card U + k*(B-1) ≤ m ∧
      (clipped H G k m).Connected ∧ plateau (clipped H G k m) m ∧
      gap (clipped H G k m) = max 0 ((η:ℝ) + s*(soft .complex T.Adj - q)) := by
  obtain ⟨N,U,hU,R,hr⟩ := rational_shift η hη
  let H := repeatGraph T s ⊕g R
  obtain ⟨k,m,hk,hm,hb,hc⟩ := choose_sizes h.1 (Fintype.card ((Fin s × W) ⊕ U)) N p
  obtain ⟨h₁,h₂,h₃⟩ := clipped_plateau h hk hm hb H
  refine ⟨_,inferInstance,H,k,m,hk,hm,hb,h₁,h₂,?_⟩
  have hq : (s:ℝ)*(q:ℝ) = p := by exact_mod_cast hp
  rw [h₃, hc]
  unfold H
  rw [soft_add,soft_repeat,(hr .complex).2]
  congr 1
  linarith

theorem clip_unit (T : SimpleGraph W) (q η : ℚ)
    (hs : 1 ≤ s) (p : ℤ) (hp : (s:ℚ)*q = p) (hη : 0 ≤ η) :
    ∃ (B : ℕ) (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      unitValues G B ∧ ∃ (U : Type) (_ : Fintype U) (H : SimpleGraph U) (k m : ℕ),
      1 ≤ k ∧ 1 ≤ m ∧ Fintype.card U + k*(B-1) ≤ m ∧
      (clipped H G k m).Connected ∧ plateau (clipped H G k m) m ∧
      gap (clipped H G k m) = max 0 ((η:ℝ) + s*(soft .complex T.Adj - q)) := by
  obtain ⟨B,V,hV,G,hG⟩ := unit_available
  exact ⟨B,V,hV,G,hG,clipping hG T q η hs p hp hη⟩

end BoundaryDomains.Clip
