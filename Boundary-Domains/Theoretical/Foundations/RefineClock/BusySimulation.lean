import Theoretical.Foundations.RefineClock.TimedCompilation
import Theoretical.Foundations.BusyScales.ScaleOrders

/-! # Compiling one interpreter's stopping times as another's outputs -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

open Nat.Partrec Denumerable

variable {M N : Interpreter}

theorem Universal.compile_search (h : Universal M) {r : ℕ × ℕ → Prop}
    (hr : Computes Zero r) :
    ∃ f : ℕ → ℕ, Run Zero f ∧ ∀ e y,
      (∃ t, M (f e) t = some y) ↔ r (e,y) ∧ ∀ j < y, ¬r (e,j) := by
  obtain ⟨c,hc⟩ := search_program (hr.comp (Run.fst.unpair.right.pair Run.snd))
  obtain ⟨g,hg,he⟩ := h.2 (ofNat Code c)
  refine ⟨_,hg.comp ((Run.const c).npair Run.id),fun e y => ?_⟩
  rw [he]
  simpa only [execute,Nat.unpair_pair,id] using hc e y

theorem Universal.simulates (h : Universal M) (g : Universal N) :
    ∃ f : ℕ → ℕ, Run Zero f ∧ ∀ e, clockTime M e ≤ clockTime N (f e) := by
  obtain ⟨f,hf,he⟩ := g.compile_search h.stop_test
  refine ⟨f,hf,fun e => ?_⟩
  by_cases ht : ∃ t, stopped M e t
  · obtain ⟨j,hj⟩ := (he e _).mpr ⟨Nat.find_spec ht,fun _ hi => Nat.find_min ht hi⟩
    have hn : ∃ t, stopped N (f e) t := stopped_iff.mpr ⟨j,_,hj⟩
    have hfin : stopped N (f e) (clockTime N (f e)) :=
      Nat.sInf_mem (s:={t | stopped N (f e) t}) hn
    obtain ⟨k,_,hk,_⟩ := hfin
    have hy := ((he e _).mp ⟨k,hk⟩).1
    exact (Nat.sInf_le (s:={t | stopped M e t}) hy).trans (Nat.sub_le _ _)
  · rw [clock_zero ht]
    exact Nat.zero_le _

theorem clock_le_bound {e k : ℕ} (h : length e ≤ k) : clockTime M e ≤ clockBound M k := by
  exact le_trans (Finset.le_sup (f:=clockTime M) (Finset.mem_range.mpr (length_le.mp h)))
    (le_max_right _ _)

theorem Universal.rescale (h : Universal M) (g : Universal N) :
    ∃ u : ℕ → ℕ, Run Zero u ∧ ∀ k, clockBound M k ≤ clockBound N (paddingScale u k) := by
  obtain ⟨f,hf,he⟩ := h.simulates g
  refine ⟨_,length_run.comp hf,fun k => max_le (le_max_left _ _) (Finset.sup_le ?_)⟩
  intro e hi
  have hs := length_le.mpr (Finset.mem_range.mp hi)
  exact (he e).trans (clock_le_bound (padding_bounds (u:=fun i => length (f i)) hs))

end BoundaryDomains.Effective
