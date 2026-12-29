import Theoretical.Foundations.DiagonalGame.DiagonalDeletion
import Theoretical.Foundations.DiagonalGame.OrderedWins
import Theoretical.Foundations.DiagonalGame.IndependentAnswers

/-! # The optimum at every positive slot count, including shared randomness -/

noncomputable section
namespace BoundaryDomains.Diagonal

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {V : Type*} {N : ℕ} {G : SimpleGraph V} {A B : Fin N → Option V}

theorem classical_value [Fintype V] (G : SimpleGraph V) (hn : 0 < N) :
    IsGreatest {p : ℝ | ∃ A B : Fin N → Option V, probability G A B = p}
      (1 - 1/(N:ℝ) + (min N G.indepNum:ℕ)/(N:ℝ)^2) := by
  constructor
  · obtain ⟨A,he,hl⟩ := optimal_slots G N
    exact ⟨A,A,by simp [score_formula G A A hn,he,hl]⟩
  rintro _ ⟨A,B,rfl⟩
  rw [score_formula G A B hn]
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sub_le_iff_le_add.mpr
  exact_mod_cast active_bound G A B

theorem shared_randomness [Fintype V] {ι : Type*} [Fintype ι]
    (G : SimpleGraph V) (hn : 0 < N) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    IsGreatest {p : ℝ | ∃ A B : ι → Fin N → Option V,
      ∑ i, w i * probability G (A i) (B i) = p}
      (1 - 1/(N:ℝ) + (min N G.indepNum:ℕ)/(N:ℝ)^2) := by
  have hc := classical_value G hn
  constructor
  · obtain ⟨A,B,he⟩ := hc.1
    exact ⟨fun _ => A,fun _ => B,by rw [← sum_mul,hs,one_mul,he]⟩
  rintro _ ⟨A,B,rfl⟩
  calc
    _ ≤ ∑ i, w i * (1 - 1/(N:ℝ) + (min N G.indepNum:ℕ)/(N:ℝ)^2) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc.2 ⟨A i,B i,rfl⟩) (hw i)
    _ = _ := by rw [← sum_mul,hs,one_mul]

end BoundaryDomains.Diagonal
