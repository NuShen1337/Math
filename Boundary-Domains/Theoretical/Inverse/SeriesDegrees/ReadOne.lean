import Theoretical.Inverse.SeriesDegrees.OmittedIndex
import Theoretical.Foundations.OracleValues.ReadCuts

/-! # Isolating a summand of a known total by two strict searches -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Controller Finset

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

theorem upper_from_omission {v r t : ℝ} {q : ℚ} (ht : t = v + r) :
    v < (q:ℝ) ↔ ∃ s : ℚ, (s:ℝ) < r ∧ t < ((q+s:ℚ):ℝ) := by
  constructor
  · intro h
    obtain ⟨s,h₁,h₂⟩ := exists_rat_btwn (show t - q < r by linarith)
    refine ⟨s,h₂,?_⟩
    rw [Rat.cast_add]
    linarith
  · rintro ⟨s,h₁,h₂⟩
    rw [Rat.cast_add] at h₂
    linarith

theorem read_one {w : ℕ → ℝ}
    (h : Lists X (fun p : ℕ × ℚ => (p.2:ℝ) < w p.1))
    (hp : ∀ i, 0 ≤ w i) (hs : Summable w)
    (ht : Reads X (∑' i, w i)) : Measures X w := by
  have he := omitted_list h hp hs
  have hc : Lists X (fun p : (ℕ × ℚ) × ℚ =>
      (p.2:ℝ) < (∑' j, if j = p.1.1 then 0 else w j) ∧
      (∑' j, w j) < ((p.1.2+p.2:ℚ):ℝ)) :=
    (he.comp (Run.fst.left.pair Run.snd)).and
      (ht.upper.comp ((Run.const 0).pair (Run.fst.right.qadd Run.snd)))
  exact measure_cuts h (hc.exists_code.ext fun p =>
    (upper_from_omission (q:=p.2) (hs.tsum_eq_add_tsum_ite p.1)).symm)

end BoundaryDomains.Effective
