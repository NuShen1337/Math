import Theoretical.Inverse.ImaginaryTrace.RelativeCost
import Theoretical.Inverse.RankIdeal.RankStar

/-! # Every fixed polynomial loses vanishing normalized rank after taking a sign corner -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix Filter Topology Program RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι κ L : Type} {D : Tower} {ε : ℚ}

variable {T : ∀ i, Table ι (D.ord i)} {j : ι}

theorem orientation_loss_limit (hs : D.null (fun i => T i j * T i j + 1))
    (hc : ∀ a, D.null (fun i => T i j * T i a - T i a * T i j)) (f : Expr ι) :
    Tendsto (fun i => (occurrences (cornerCost j (T i)) f:ℝ) / D.ord i)
      (D.ω : Filter D.index) (𝓝 0) := by
  unfold Tower.null at hs hc
  induction f with
  | var a =>
    have hl := ((hc a).add (hs.const_mul 2)).const_mul 2
    simpa only [occurrences,cornerCost,crossingDefect,signDefect,Nat.cast_mul,Nat.cast_add,
      Nat.cast_ofNat,mul_div_assoc,add_div,mul_zero,add_zero] using hl
  | const => simp [occurrences]
  | add f g hf hg | mul f g hf hg =>
    simpa only [occurrences,Nat.cast_add,add_div,add_zero] using hf.add hg
  | adj _ h => exact h

theorem orientation_limit (ht : ∀ i, Feasible .complex (T i))
    (hs : D.null (fun i => T i j * T i j + 1))
    (hc : ∀ a, D.null (fun i => T i j * T i a - T i a * T i j)) :
    ∃ (r : D.index → ℕ) (Y : ∀ i, Table ι (r i)),
      (∀ i, 0 < r i ∧ r i ≤ D.ord i ∧ D.ord i ≤ 2*r i) ∧
      (∀ i, Feasible .complex (Y i)) ∧ (∀ i, Y i j = Complex.I • (1 : Square (r i))) ∧
      ∀ f : Expr ι, D.null (fun i => eval (T i) f) →
        Tendsto (fun i => ((eval (Y i) f).rank:ℝ) / r i) (D.ω : Filter D.index) (𝓝 0) := by
  choose r Y hr hu hb hy hj h using fun i => orient_cost j (D.pos i) (ht i)
  refine ⟨r,Y,fun i => ⟨hr i,hu i,hb i⟩,hy,hj,fun f hf => ?_⟩
  unfold Tower.null at hf
  have hl := (hf.add (orientation_loss_limit hs hc f)).const_mul 2
  rw [add_zero,mul_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => by positivity) (fun i => h i f)

end BoundaryDomains.Moment
