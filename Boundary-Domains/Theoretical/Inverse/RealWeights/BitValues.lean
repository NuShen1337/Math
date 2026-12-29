import Theoretical.Inverse.RealWeights.ThresholdTest
import Theoretical.Inverse.RealWeights.MaskSearch

/-! # Deciding each digit from a name of the weighted sum -/

noncomputable section
namespace BoundaryDomains.Digit

open Effective Finset Filter
open scoped Classical Topology

variable {A : Type} [Alphabet A] {X : Oracle} {W : ℕ → ℝ} {B : ℕ → Prop} {x c : ℝ}

theorem reads_bits (hw : Summable W) (hp : ∀ i, 0 < W i)
    (ht : ∀ i, ∑' j, W (j+(i+1)) < W i/3)
    (hm : Measures X W) (hx : Reads X (∑' j, chosen W B j)) : Computes X B := by
  have hl := list_prefix hm hx
  have hb : Computes X (fun v : ℕ × ℕ => v.2.testBit v.1) := Run.snd.bit Run.fst
  apply Lists.decide
  · apply (hl.and hb.lists).exists_code.ext
    intro n
    have hn := Nat.lt_succ_self n
    constructor
    · rintro ⟨m,hm,h⟩
      exact ((check_prefix hw hp ht B m (n+1)).mp hm n hn).mp h
    intro h
    obtain ⟨m,he⟩ := encode B (n+1)
    exact ⟨m,(check_prefix hw hp ht B m (n+1)).mpr he,(he n hn).mpr h⟩
  apply (hl.and hb.not.lists).exists_code.ext
  intro n
  have hn := Nat.lt_succ_self n
  constructor
  · rintro ⟨m,hm,h⟩
    exact fun hh => h (((check_prefix hw hp ht B m (n+1)).mp hm n hn).mpr hh)
  intro h
  obtain ⟨m,he⟩ := encode B (n+1)
  exact ⟨m,(check_prefix hw hp ht B m (n+1)).mpr he,fun hh => h ((he n hn).mp hh)⟩

end BoundaryDomains.Digit
