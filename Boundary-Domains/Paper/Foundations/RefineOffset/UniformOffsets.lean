import Paper.Foundations.RefineOffset.UniformCorrection
import Theoretical.Foundations.RefineOffset.ShiftArithmetic
import Paper.Foundations.EffectiveCuts.BranchValue

/-! # All nonnegative rational offsets from a single graph algorithm -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

theorem uniform_offsets :
    ∃ (R : ℚ → Graph) (N : ℚ → ℕ), Run Zero R ∧ Run Zero N ∧
      ∀ q : ℚ, 0 ≤ q → ∀ F : Coeff, strict F (R q).G.Adj = (N q:ℝ)+q ∧
        soft F (R q).G.Adj = (N q:ℝ)+q := by
  obtain ⟨L,C,hL,hC,he⟩ := uniform_correction
  have hq : Run Zero (fun q : ℚ => max 0 q) := (Run.const 0).qmax Run.id
  obtain ⟨b,p,hb,hp,hbp⟩ := hq.denominators (fun _ => le_max_left _ _)
  let R (q : ℚ) := (((L (b q)).copies (b q-1)).union (Graph.empty 1)).copies (p q)
  have hR : Run Zero R :=
    (((hL.comp hb).copies (hb.nsub (.const 1))).union (.const (Graph.empty 1))).copies hp
  refine ⟨R,_,hR,hp.nmul ((hb.nsub (.const 1)).nmul (hC.comp hb)),fun q h F => ?_⟩
  obtain ⟨hd,hr⟩ := hbp q
  rw [max_eq_right h] at hr
  have hh : (p q:ℝ) / b q = (q:ℝ) := by
    rw [div_eq_iff (by exact_mod_cast (ne_of_gt hd)),mul_comm]
    exact_mod_cast hr.symm
  have ht : (p q:ℝ) * (((b q-1:ℕ):ℝ)*((C (b q):ℝ)-1/b q)+1) =
      ((p q*((b q-1)*C (b q)):ℕ):ℝ)+(q:ℝ) := by
    rw [← hh,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hd,Nat.cast_one]
    field_simp
    ring
  obtain ⟨hs,ha⟩ := (he (b q) hd).2.1 F
  have hi : strict F (Graph.empty 1).G.Adj = 1 ∧ soft F (Graph.empty 1).G.Adj = 1 := by
    simpa only [Nat.cast_one] using! Clip.isolated_endpoints 1 F
  unfold R Graph.copies Graph.union
  rw [label_strict,Clip.strict_repeat,label_strict,Clip.strict_add,label_strict,
    Clip.strict_repeat,hs,hi.1,label_soft,Clip.soft_repeat,label_soft,Clip.soft_add,
    label_soft,Clip.soft_repeat,ha,hi.2]
  exact ⟨ht,ht⟩

end BoundaryDomains.Effective
