import Paper.Foundations.FiniteDecision.ElevenAxes
import Theoretical.Foundations.FiniteDecision.SignalSize
import Paper.Foundations.FiniteDecision.InvDimension

/-! # Real inversion at the physical orders eleven and twenty-two -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

open Filter

theorem threshold_ratio [Fintype W] {B : ℕ} (hc : Fintype.card W = 11*B) :
    (Fintype.card W:ℝ) / 11 = B := by
  rw [hc,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem fixed_orders [Fintype J] [Fintype V] (q : J → Clause V) :
    ∃ p : Fin (rows (presentation q)).length → Row (Wires (presentation q)),
    ∃ H : SimpleGraph (GlobalGraph p),
      (∀ j, List.ofFn (p j).word = (rows (presentation q))[j].letters) ∧
      (∀ u v, H.Adj u v ↔ globalEdge p u v ∨ globalEdge p v u) ∧
      Fintype.card (GlobalGraph p) ≤ 11 * quotaBound (Fintype.card V + 1)
        (costBound (Fintype.card V) (Fintype.card J)) ∧
      let t := (Fintype.card (GlobalGraph p) : ℝ) / 11
      (t ≤ optimum .complex H.Adj 11 0 ↔ Solvable q) ∧
      (t ≤ optimum .real H.Adj 22 0 ↔ Solvable q) ∧
      (∀ d, 0 < d →
        (t ≤ optimum .complex H.Adj d 0 ↔ Solvable q ∧ 11 ∣ d) ∧
        (t ≤ optimum .real H.Adj d 0 ↔ Solvable q ∧ 22 ∣ d)) ∧
      (¬Solvable q → soft .complex H.Adj < t) := by
  obtain ⟨p,H,hp,he,hc,hq,_,hw,hr,ht⟩ := eleven_axes (presentation q)
  refine ⟨p,H,hp,he,?_,?_⟩
  · rw [hc]
    refine Nat.mul_le_mul_left _ (hq.trans ?_)
    rw [Fintype.card_option]
    have h := presentation_budget q
    unfold quotaBound
    gcongr
  dsimp only
  rw [threshold_ratio hc]
  have hs (h : globalQuota p ≤ soft .complex H.Adj) : Solvable q := by
    let w := Ultrafilter.of (atTop : Filter ℕ)
    have hf : (w : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    obtain ⟨X,hx,hm⟩ := ht h w hf
    exact inv_sound w hf hx hm
  have hl (h : Solvable q) : globalQuota p ≤ optimum .complex H.Adj 11 0 :=
    (hw 1 one_pos (lift_real_solution h 1)).ge
  have hh := fun d hd => threshold_orders (d := d) hs hl hr hd
  exact ⟨by simpa using (hh 11 (by decide)).1,by simpa using (hh 22 (by decide)).2,
    hh,fun h => lt_of_not_ge (mt hs h)⟩

end BoundaryDomains.FiniteTest
