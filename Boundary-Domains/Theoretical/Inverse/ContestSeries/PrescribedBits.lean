import Theoretical.Inverse.DiscountCode.HaltingPattern
import Theoretical.Inverse.ContestWords.ContestPrinter
import Theoretical.Inverse.ArenaTransfer.HaltingContests

/-! # Neither the printer nor its schedule calls the membership oracle -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

open Controller
variable {g : ℕ → Mark} {T : ℕ → ℕ} {L : ℕ → Contest} {b : ℕ → Bool}

theorem prescribed (hm : MIPHalting) (he : Lists Zero E) :
    ∃ (p : Counter.Cmd) (T : ℕ → ℕ) (L : ℕ → Contest) (b : ℕ → Bool),
      Run Zero T ∧ Run Zero (fun i => (L i).slots) ∧
      GamePrint (Counter.printer p) T L ∧
      (∀ i, (i+2)^3*(T i+1) ≤ T (i+1)) ∧
      (∀ i, b i=true ↔ interlace E i) ∧ (∀ i, (L i).Decides (b i)) := by
  obtain ⟨f,hf,heq⟩ := halting_pattern he
  obtain ⟨L,hl,hd⟩ := halting_contests hm hf
  obtain ⟨p,T,ht,hp,hs⟩ := Counter.contest_printer hl
  exact ⟨p,T,L,fun i => decide (Halt (f i)),ht,Counter.slots_run hl,hp,hs,
    fun i => (decide_eq_true_iff).trans (heq i).symm,hd⟩

end BoundaryDomains.Discount
