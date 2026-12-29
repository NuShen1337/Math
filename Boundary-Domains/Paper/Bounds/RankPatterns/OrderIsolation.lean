import Paper.Bounds.RankPatterns.WindowCount
import Paper.Foundations.Resources.Stability

/-! # One positive interval on which all bounded-order rank tuples are exact -/

noncomputable section
namespace BoundaryDomains.Bounds.Patterns

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type} {F : Coeff} {E : V → V → Prop}
  {d n : ℕ} {P Q : Table V d} {A : Square d} {z w : ℝ} {r s : V → ℕ}

variable [Fintype V]

theorem isolated (hF : F = .real ∨ F = .complex) (E : V → V → Prop) (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z, 0 ≤ z → z < δ → feasible F E d z = feasible F E d 0 := by
  let A := threshold F E d '' {r | ∀ i, r i ≤ d}
  let C := insert (1:ℝ) (A ∩ Set.Ioi 0)
  have hf : C.Finite := ((window_count F E d).1.inter_of_left _).insert _
  obtain ⟨δ,hδ,hm⟩ := Set.Finite.exists_minimalFor id C hf ⟨1,Set.mem_insert _ _⟩
  have hp : 0 < δ := by
    rcases hδ with rfl|h
    · exact zero_lt_one
    · exact h.2
  refine ⟨δ,hp,?_⟩
  intro z hz ht
  ext r
  rw [at_window hF hz,at_window hF le_rfl]
  refine and_congr_right fun hr => ⟨?_,fun h => h.trans hz⟩
  intro h
  by_contra! hpos
  have hh : threshold F E d r ∈ C := Set.mem_insert_of_mem _ ⟨⟨r,hr,rfl⟩,hpos⟩
  exact (h.trans_lt ht).not_ge (hm hh (h.trans ht.le))

theorem uniform_isolation (hF : F = .real ∨ F = .complex) (E : V → V → Prop) (D : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z, 0 ≤ z → z < δ → ∀ d ≤ D,
      feasible F E d z = feasible F E d 0 := by
  induction D with
  | zero =>
    obtain ⟨δ,hδ,h⟩ := isolated hF E 0
    refine ⟨δ,hδ,fun z hz ht d hd => ?_⟩
    rw [Nat.eq_zero_of_le_zero hd]
    exact h z hz ht
  | succ D ih =>
    obtain ⟨δ,hδ,h⟩ := ih
    obtain ⟨b,hb,hb'⟩ := isolated hF E (D+1)
    refine ⟨min δ b,lt_min hδ hb,fun z hz ht d hd => ?_⟩
    rcases hd.eq_or_lt with rfl|hn
    · exact hb' z hz (lt_min_iff.mp ht).2
    · exact h z hz (lt_min_iff.mp ht).1 _ (Nat.le_of_lt_succ hn)

theorem value_of_isolation (hz : 0 ≤ z) (h : feasible F E d z = feasible F E d 0) :
    optimum F E d z = optimum F E d 0 := by
  obtain ⟨P,hP,hp⟩ := optimum_attained F E d hz
  have hr : (fun i => (P i).rank) ∈ feasible F E d 0 := h ▸
    (show (fun i => (P i).rank) ∈ feasible F E d z from ⟨P,hP,fun _ => rfl⟩)
  obtain ⟨Q,hQ,hq⟩ := hr
  refine le_antisymm ?_ (optimum_mono _ _ _ le_rfl hz)
  rw [← hp]
  simpa only [score,totalRank,hq] using hQ.le_optimum

end BoundaryDomains.Bounds.Patterns
