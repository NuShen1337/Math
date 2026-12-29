import Paper.Inverse.GamesInput.CommonCost
import Theoretical.Inverse.ContestSeries.PrescribedBits
import Paper.Inverse.ContestSeries.CostPattern

/-! # A single finite list of rational tests with the prescribed price -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

open Controller
variable {g : ℕ → Mark} {T : ℕ → ℕ} {L : ℕ → Contest} {b : ℕ → Bool}
open Program

theorem paid_schedule (siegel : Factor.SiegelFourSquares) (hm : MIPHalting)
    (he : Lists Zero E) :
    ∃ (p : Counter.Cmd) (W : Weights) (L : ℕ → Contest) (b : ℕ → Bool),
      let C := Counter.engine p
      let A := emit false (Counter.tag p)
      let ρ := (unitPrice C A)^2
      let u := quoted W (interlace E) ρ
      GamePrint (Counter.printer p) W.time L ∧ W.slots = (fun i => (L i).slots) ∧
      W.base = radix (speed C A) ∧ (∀ i, b i = true ↔ interlace E i) ∧
      (∀ i, (L i).Decides (b i)) ∧ 0 < ρ ∧ ρ < 1 ∧ Price E u ∧
      Tracks W (interlace E) (proceeds (unitPrice C A) W.time (payments L b)) ∧
      ∀ F, best F (device C A) 0 = u := by
  obtain ⟨p,T,L,b,hr,hs,hg,ht,hb,hd⟩ := prescribed hm he
  let C := Counter.engine p
  let a := Counter.tag p
  let A := emit false a
  let k := speed C A
  obtain ⟨hp,hq,_⟩ := price_ok C A
  obtain ⟨W,hbase,hT,hL⟩ := game_weights hg hr hs ht k
  have h₁ : 0 < unitPrice C A := by exact_mod_cast hp
  have h₂ : unitPrice C A < 1 := by exact_mod_cast hq
  have hi := (price_pattern (k:=k) he hg hr hs ht hb hp hq).1
  have hu := cost_formula hT hL hb (unitPrice C A)
  refine ⟨p,W,L,b,?_,hL,hbase,hb,hd,sq_pos_of_pos h₁,pow_lt_one₀ h₁.le h₂ (by decide),?_,?_,?_⟩
  · rwa [hT]
  · rw [← hu]
    exact hi
  · rw [hT]
    exact payment_tracks hbase hT hL hb hp hq
  · intro F
    exact (common_cost (C:=C) (a:=a) siegel hg hd F).trans hu

theorem paid_list (siegel : Factor.SiegelFourSquares) (hm : MIPHalting)
    (he : Lists Zero E) :
    ∃ (p : Counter.Cmd) (W : Weights) (ρ : ℚ) (u : ℝ),
      0 < ρ ∧ ρ < 1 ∧ Price E u ∧ u=quoted W (interlace E) ρ ∧
      ∀ F, best F (device (Counter.engine p) (emit false (Counter.tag p))) 0=u := by
  obtain ⟨p,W,L,b,h⟩ := paid_schedule siegel hm he
  let C := Counter.engine p
  let A := emit false (Counter.tag p)
  let ρ := (unitPrice C A)^2
  obtain ⟨_,_,_,_,_,hρ,hρ',hi,_,hv⟩ := h
  exact ⟨p,W,ρ,quoted W (interlace E) ρ,hρ,hρ',hi,rfl,hv⟩

end BoundaryDomains.Discount
