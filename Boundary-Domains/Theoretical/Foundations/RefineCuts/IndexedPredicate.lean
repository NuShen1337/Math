import Statement.Foundations.RefineCuts.PredicateIndex
import Theoretical.Foundations.Busy.HaltTime
import Theoretical.Foundations.Oracle.PiLogic

/-! # The common search relation for all binary checker programs -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

open Nat.Partrec Encodable Denumerable

theorem checker_code {r : ℕ × ℕ → Prop} (hr : Computes Zero r) :
    ∃ c : ℕ, ∀ i y, execute (Nat.pair c (Nat.pair i y)) = Part.some (flag r (i,y)) := by
  have hw : Run Zero (fun n : ℕ => flag r n.unpair.2.unpair) :=
    hr.flag_run.comp Run.id.unpair.right.unpair
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hw.computable)
  refine ⟨encode c,fun i y => ?_⟩
  unfold execute
  rw [Nat.unpair_pair,ofNat_encode,hc]
  simp only [PFun.coe_val,Nat.unpair_pair]

theorem sentence_code {r : ℕ × ℕ → Prop} (hr : Computes Zero r) :
    ∃ c, (∀ i y, accepts c i y ↔ r (i,y)) ∧
      (sentence c ↔ ∀ i, 0 < i → ∃ y, r (i,y)) := by
  obtain ⟨c,hc⟩ := checker_code hr
  have he (i y : ℕ) : accepts c i y ↔ r (i,y) := by
    rw [accepts,hc]
    by_cases h : r (i,y) <;> simp [flag,h]
  exact ⟨c,he,by simp only [sentence,he]⟩

theorem sentence_level : PiTwo sentence := by
  have hr : Computes Zero (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
      finiteRun (Nat.pair p.1.1.1 (Nat.pair (p.1.1.2+1) p.1.2)) p.2 = some 0) :=
    test_output (Run.fst.left.left.npair (Run.fst.left.right.succ.npair Run.fst.right))
      Run.snd (.const 0)
  have hy : Lists Zero (fun t : (ℕ × ℕ) × ℕ =>
      accepts t.1.1 (t.1.2+1) t.2) := by
    refine hr.lists.exists_code.ext ?_
    intro p
    constructor
    · rintro ⟨j,hj⟩
      exact Code.evaln_sound (x:=0) hj
    · intro h
      obtain ⟨j,hj⟩ := Code.evaln_complete.mp h
      exact ⟨j,hj⟩
  refine (PiTwo.of_all hy.exists_code).ext ?_
  intro c
  exact ⟨fun h i hi => by simpa only [Nat.sub_add_cancel hi] using h (i-1),
    fun h i => h (i+1) (Nat.succ_pos i)⟩

end BoundaryDomains.Effective
