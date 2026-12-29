import Paper.Foundations.GameCoding.UniformSaturation
import Theoretical.Foundations.Oracle.PiLogic
import Theoretical.Foundations.Oracle.FiniteSimulation
import Theoretical.Foundations.Oracle.SearchMachine

/-! # One saturation map for indexed searches -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

open Saturation

theorem totality_level :
    PiTwo (fun e : ℕ => ∀ i, Halt (Nat.pair e.unpair.1 (Nat.pair e.unpair.2 i))) := by
  exact PiTwo.of_all (halting_list.comp (Run.fst.unpair.left.npair
    (Run.fst.unpair.right.npair Run.snd)))

theorem totality_specialization {p : ℕ → Prop} (hp : PiTwo p) :
    ∃ f : ℕ → ℕ, Run Zero f ∧ ∀ e, p e ↔
      ∀ i, Halt (Nat.pair (f e).unpair.1 (Nat.pair (f e).unpair.2 i)) := by
  obtain ⟨r,hr,he⟩ := hp.tests
  obtain ⟨c,hc⟩ := list_code (hr.comp Run.id.unpair)
  refine ⟨_,(Run.const c).npair Run.id,fun e => (he e).trans (forall_congr' ?_)⟩
  intro i
  simpa only [Nat.unpair_pair,id] using hc (Nat.pair e i)

theorem totality_sentence {r : ℕ × ℕ → Prop} (hr : Computes Zero r) :
    ∃ e : ℕ, (∀ i, 0 < i → ∃ y, r (i,y)) ↔
      ∀ i, Halt (Nat.pair e.unpair.1 (Nat.pair e.unpair.2 i)) := by
  have h : Lists Zero (fun t : (ℕ × ℕ) × ℕ => r (t.1.2 + 1,t.2)) :=
    hr.lists.comp ((Run.fst.right.nadd (Run.const 1)).pair Run.snd)
  obtain ⟨f,_,he⟩ := totality_specialization (PiTwo.of_all h.exists_code)
  refine ⟨f 0,Iff.trans ?_ (he 0)⟩
  exact ⟨fun h i => h (i+1) (Nat.succ_pos _),
    fun h i hi => by simpa only [Nat.sub_add_cancel hi] using h (i-1)⟩

theorem MNYCompression.programs (h : MNYCompression) :
    ∃ (F : Samples) (c : ℕ × ℕ → ℕ), Uniform F ∧ Run Zero c ∧ Numbering F c ∧
      (∀ e, Saturated (F.table e).G (F.m e)
        (∀ i, Halt (Nat.pair e.unpair.1 (Nat.pair e.unpair.2 i)))) ∧
      ∀ e d, 0 < d → optimum .complex (F.table e).G.Adj d 0 < F.m e := by
  exact h.labelled_unattained _ totality_level

end BoundaryDomains.Effective
