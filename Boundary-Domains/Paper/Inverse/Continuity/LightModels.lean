import Paper.Inverse.Continuity.LightEndpoints
import Paper.Inverse.Shortening.Shortening
import Theoretical.Inverse.GraphScore.SimpleEdges

/-! # The two readings of the first simple graph for a general input -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

open Short Program

theorem same_envelope [Fintype W] [Fintype I] {E : W → W → Prop} {E' : I → I → Prop}
    (h : ∀ d z, optimum F E d z = optimum F E' d z) (hz : 0 ≤ z) :
    envelope F E z = envelope F E' z := by
  apply le_antisymm
  · refine envelope_le hz fun d hd P hp => hp.le_optimum.trans ?_
    rw [h]
    exact optimum_le_envelope _ _ hd hz
  · refine envelope_le hz fun d hd P hp => hp.le_optimum.trans ?_
    rw [← h]
    exact optimum_le_envelope _ _ hd hz

theorem same_endpoints [Fintype W] [Fintype I] {E : W → W → Prop} {E' : I → I → Prop}
    (h : ∀ d z, optimum F E d z = optimum F E' d z) :
    strict F E = strict F E' ∧ soft F E = soft F E' := by
  refine ⟨same_envelope h le_rfl,le_antisymm (le_soft fun z hz => ?_) (le_soft fun z hz => ?_)⟩
  · rw [← same_envelope h hz.le]
    exact soft_le_envelope _ _ hz
  · rw [same_envelope h hz.le]
    exact soft_le_envelope _ _ hz

theorem first_graph [Fintype J] [Fintype V] (f : J → Expr V) :
    ∃ p : Fin (rows f).length → Row (Wires f), ∃ H : SimpleGraph (Light p),
      (strict .complex H.Adj = amount p ↔ Nonempty (RankModel .complex f)) ∧
      (soft .complex H.Adj = amount p ↔ Nonempty (HSModel .complex f)) ∧
      ∀ m, 0 < m →
        (price .complex f m 0 / 2^200 ≤
          (amount p:ℝ) - optimum .complex H.Adj (11*m) 0) ∧
        ((amount p:ℝ) - optimum .complex H.Adj (11*m) 0 ≤ price .complex f m 0 / 11) ∧
        ∃ Y : Table (Wires f) m, Feasible .complex Y ∧
          (∀ X : Table (Wires f) m, Feasible .complex X →
            ∑ j, hsSquare (eval Y (shorten f j)) ≤ ∑ j, hsSquare (eval X (shorten f j))) ∧
          ∀ z : ℝ, 0 ≤ z → z ≤ 1/40 → (∑ j, hsSquare (eval Y (shorten f j))) ≤
            (2:ℝ)^200 * (((rows f).length:ℝ)*z^2 +
              ((amount p:ℝ) - optimum .complex H.Adj (11*m) z)) := by
  obtain ⟨p,hp⟩ := short_rows f
  obtain ⟨H,he⟩ := light_simple p
  obtain ⟨ha,hb⟩ := same_endpoints (he .complex)
  refine ⟨p,H,?_,?_,fun m hm => ?_⟩
  · rw [ha,light_strict p (shorten f) hp,same_rank]
  · rw [hb,light_soft p (shorten f) hp,same_hs]
  · rw [← strict_price f,he]
    refine ⟨light_reverse p _ (fun j => hp j) hm,light_price p _ (fun j => hp j) hm le_rfl,?_⟩
    simpa only [he,Fintype.card_fin] using light_minimum p (shorten f) (fun j => hp j) hm

end BoundaryDomains.Compiler
