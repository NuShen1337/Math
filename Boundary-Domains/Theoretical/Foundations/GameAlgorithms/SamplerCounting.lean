import Statement.Foundations.GameAlgorithms.QuestionDistributions
import Statement.Foundations.GameAlgorithms.GameAlgorithm

/-! # Computing rational probabilities by counting random tapes -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation Finset
open scoped Classical Matrix

variable {m n : ℕ} {H : Games}

theorem drawCount_computable {draws : ℕ → ℕ} {sample : ℕ × ℕ → ℕ × ℕ}
    (hd : Computable draws) (hs : Computable sample) :
    Computable (drawCount draws sample) := by
  let step := fun (w : ℕ × ℕ × ℕ) (k : ℕ × ℕ) =>
    k.2 + if sample (w.1,k.1) = w.2 then 1 else 0
  have he : Computable₂ step := by
    apply Computable₂.mk
    have ht : Computable (fun w : (ℕ × ℕ × ℕ) × ℕ × ℕ =>
        sample (w.1.1,w.2.1) == w.1.2) :=
      Primrec.beq.to_comp.comp (hs.comp ((Computable.fst.comp Computable.fst).pair
        (Computable.fst.comp Computable.snd))) (Computable.snd.comp Computable.fst)
    apply (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (ht.cond (Computable.const 1) (Computable.const 0))).of_eq
    intro w
    simp [step,cond_eq_ite]
  apply ((hd.comp Computable.fst).nat_rec (Computable.const 0) he).of_eq
  intro w
  unfold drawCount
  induction draws w.1 with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    simp [step,ih]

theorem GameAlgorithm.reindex (h : GameAlgorithm H) {b : ℕ → ℕ} (hb : Computable b) :
    GameAlgorithm (H.reindex b) := by
  obtain ⟨hq,ha,⟨u,v,hu,hv,hw⟩,c,hc,hr⟩ := h
  refine ⟨hq.comp hb,ha.comp hb,⟨_,_,hu.comp ((hb.comp Computable.fst).pair Computable.snd),
    hv.comp ((hb.comp Computable.fst).pair Computable.snd),fun e => hw (b e)⟩,
    _,hc.comp ((hb.comp Computable.fst).pair Computable.snd),fun e => hr (b e)⟩

theorem sampled_algorithm (hr : ruleAlgorithm H) (h : sampledQuestions H) : GameAlgorithm H := by
  obtain ⟨draws,sample,hd,hs,hp,hw⟩ := h
  refine ⟨hr.1,hr.2.1,⟨_,_,drawCount_computable hd hs,Computable.pred.comp
    (hd.comp (Computable.fst (β := ℕ × ℕ))),?_⟩,hr.2.2⟩
  intro e i j
  change (H.arena e).weight i j = _ / ((Nat.pred (draws e):ℚ) + 1)
  rw [hw,← Nat.cast_succ,Nat.succ_pred_eq_of_pos (hp e)]

theorem uniform_algorithm (hr : ruleAlgorithm H) (h : ∀ e, uniformQuestions (H.arena e)) :
    GameAlgorithm H := by
  have hm := Primrec.nat_mul.to_comp.comp hr.1 hr.1
  refine ⟨hr.1,hr.2.1,⟨_,_,Computable.const 1,Computable.pred.comp
    (hm.comp (Computable.fst (β := ℕ × ℕ))),?_⟩,hr.2.2⟩
  intro e i j
  have hp := (H.arena e).questions
  change (H.arena e).weight i j =
    ((1:ℕ):ℚ) / ((Nat.pred (H.questions e * H.questions e) : ℚ) + 1)
  rw [h e,← Nat.cast_succ,Nat.succ_pred_eq_of_pos (Nat.mul_pos hp hp),Nat.cast_mul,Nat.cast_one]

end BoundaryDomains.Effective
