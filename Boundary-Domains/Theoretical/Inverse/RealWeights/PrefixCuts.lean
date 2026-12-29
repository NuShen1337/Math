import Theoretical.Inverse.RealWeights.FiniteRealSum
import Theoretical.Inverse.RealWeights.TermBounds
import Theoretical.Foundations.OracleValues.ReadCuts

/-! # Both rational cuts from the oracle for the bits -/

noncomputable section
namespace BoundaryDomains.Digit

open Effective Finset Filter
open scoped Classical Topology

variable {A : Type} [Alphabet A] {X : Oracle} {W : ℕ → ℝ} {B : ℕ → Prop} {x c : ℝ}

theorem lower_cut (hw : Summable W) (hp : ∀ i, 0 < W i) (B : ℕ → Prop) (y : ℝ) :
    y < (∑' i, chosen W B i) ↔ ∃ n, y < segment W B n := by
  have hs := summable_chosen hw hp B
  constructor
  · intro he
    exact ((tendsto_order.mp hs.tendsto_sum_tsum_nat).1 y he).exists
  rintro ⟨n,hn⟩
  exact lt_of_lt_of_le hn (hs.sum_le_tsum _ (fun i _ => (chosen_bounds hp B i).1))

theorem upper_cut (hw : Summable W) (hp : ∀ i, 0 < W i)
    (ht : ∀ i, ∑' j, W (j+(i+1)) < W i/3) (B : ℕ → Prop) (y : ℝ) :
    (∑' i, chosen W B i) < y ↔ ∃ n, segment W B (n+1) + W n < y := by
  constructor
  · intro he
    have hs := (summable_chosen hw hp B).tendsto_sum_tsum_nat
    have hl := (hs.comp (tendsto_add_atTop_nat 1)).add hw.tendsto_atTop_zero
    rw [add_zero] at hl
    exact ((tendsto_order.mp hl).2 y he).exists
  rintro ⟨n,hn⟩
  linarith [(after_bit hw hp ht B n).2,hp n]

theorem bits_read (hw : Summable W) (hp : ∀ i, 0 < W i)
    (ht : ∀ i, ∑' j, W (j+(i+1)) < W i/3)
    (hm : Measures X W) (hb : Computes X B) : Reads X (∑' i, chosen W B i) := by
  have hs := segment_measure hm hb
  have hr : Run X (fun v : (ℕ × ℚ) × ℕ => v.1.2) := Run.fst.right
  have hl := hr.measure.lt (hs.comp Run.snd)
  have hu := ((hs.comp Run.snd.succ).add (hm.comp Run.snd)).lt hr.measure
  exact measure_cuts
    (hl.exists_code.ext (fun a => (lower_cut hw hp B a.2).symm))
    (hu.exists_code.ext (fun a => (upper_cut hw hp ht B a.2).symm))

end BoundaryDomains.Digit
