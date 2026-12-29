import Paper.Foundations.PrintedCorrection.CorrectionWitness
import Paper.Foundations.PrintedCorrection.CorrectionUpper

/-! # Lemma 28.1 on the printed graph with l slots per question -/

noncomputable section
namespace BoundaryDomains.PrintedCorrection

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator

variable {k d n s : ℕ} {F : Coeff} {z : ℝ}

theorem endpoints (F : Coeff) (k : ℕ) :
    strict F (graph k (weight (k+4))).Adj = (quota (k+4):ℝ) - 4/((k:ℝ)+4) ∧
    soft F (graph k (weight (k+4))).Adj = (quota (k+4):ℝ) - 4/((k:ℝ)+4) ∧
    ∃ T : Table (Copies k (weight (k+4))) (k+4), Fits F (graph k (weight (k+4))).Adj 0 T ∧
      score T = (quota (k+4):ℝ) - 4/((k:ℝ)+4) := by
  obtain ⟨T,hT,he⟩ := order_witness F k
  have hl : (quota (k+4):ℝ) - 4/((k:ℝ)+4) ≤ strict F (graph k (weight (k+4))).Adj :=
    he.ge.trans (hT.le_envelope (by omega))
  have hm := strict_le_soft F (graph k (weight (k+4))).Adj
  exact ⟨(hm.trans (soft_bound F k)).antisymm hl,(soft_bound F k).antisymm
    (hl.trans hm),T,hT,he⟩

theorem rational_correction {s : ℕ} (hs : 0 < s) :
    let l := 4*s
    let C := quota l
    let G := graph (l-4) (weight l)
    0 < C ∧ C = weight l*(1+5*(l-1)) ∧
      Fintype.card (Copies (l-4) (weight l)) + 4 = C*l ∧
      (∀ v w, edgeBit v w = true ↔ G.Adj v w) ∧
      ∀ F, strict F G.Adj = (C:ℝ)-1/s ∧ soft F G.Adj = (C:ℝ)-1/s ∧
        ∃ T : Table (Copies (l-4) (weight l)) l, Fits F G.Adj 0 T ∧ score T = (C:ℝ)-1/s := by
  have hw : 4 ≤ 4*s := by omega
  have hk : 4*s-4+4 = 4*s := Nat.sub_add_cancel hw
  have hn := weight_bound _ hw
  dsimp only
  refine ⟨Nat.mul_pos (by omega) (by omega),rfl,?_,fun _ _ => edge_bit _ _,?_⟩
  · have h := size (4*s-4) (by omega : 4 ≤ weight (4*s))
    rw [hk] at h
    unfold quota
    nth_rw 1 [show 4*s-1 = 4*s-4+3 by omega]
    exact h
  intro F
  have h := endpoints F (4*s-4)
  have hq : (↑(4*s-4:ℕ):ℝ)+4 = 4*s := by exact_mod_cast hk
  rw [hq,show (4:ℝ)/(4*s) = 1/s by field_simp,hk] at h
  exact h

end BoundaryDomains.PrintedCorrection
