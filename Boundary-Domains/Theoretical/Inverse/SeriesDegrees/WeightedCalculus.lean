import Theoretical.Inverse.SeriesDegrees.ReadOne

/-! # Positive computable weights preserve and reflect lower comparisons -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Controller Finset

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

variable {w : ℕ → ℚ} {u : ℕ → ℝ}

theorem weighted_lower (hw : Run X w) (hp : ∀ i, 0 < w i)
    (h : Lists X (fun p : ℕ × ℚ => (p.2:ℝ) < u p.1)) :
    Lists X (fun p : ℕ × ℚ => (p.2:ℝ) < (w p.1:ℝ)*u p.1) := by
  apply (h.comp (Run.fst.pair (Run.snd.qdiv (hw.comp Run.fst)))).ext
  intro p
  rw [Rat.cast_div,div_lt_iff₀ (Rat.cast_pos.mpr (hp p.1)),mul_comm]

theorem read_weighted (hw : Run X w) (hp : ∀ i, 0 < w i)
    (h : Lists X (fun p : ℕ × ℚ => (p.2:ℝ) < u p.1))
    (hu : ∀ i, 0 ≤ u i)
    (hs : Summable (fun i => (w i:ℝ)*u i))
    (ht : Reads X (∑' i, (w i:ℝ)*u i)) :
    Measures X u := by
  have hm := read_one (weighted_lower hw hp h)
    (fun i => mul_nonneg (Rat.cast_pos.mpr (hp i)).le (hu i)) hs ht
  apply measure_cuts h
  apply (hm.upper.comp (Run.fst.pair ((hw.comp Run.fst).qmul Run.snd))).ext
  intro p
  rw [Rat.cast_mul,mul_lt_mul_iff_right₀ (Rat.cast_pos.mpr (hp p.1))]

end BoundaryDomains.Effective
