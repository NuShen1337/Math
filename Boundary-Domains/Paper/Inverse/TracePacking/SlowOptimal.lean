import Statement.Inverse.TerminalValues.ExactPacking
import Paper.Foundations.Resources.Stability
import Theoretical.Inverse.Orders.SlowIndex

/-! # An asymptotically maximizing family in every physical order -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Tracial Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
variable {E : V → V → Prop} {w : Ultrafilter ℕ}

theorem slowly_maximizing [Fintype V] (E : V → V → Prop) :
    ∃ (z : ℕ → ℝ) (P : ∀ n, Table V n), Tendsto z atTop (𝓝 0) ∧
      (∀ n, Fits .complex E (z n) (P n)) ∧
      ∀ᶠ n in atTop, soft .complex E - z n ≤ score (P n) := by
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hs i : ∀ᶠ n in atTop, soft .complex E - u i ≤ optimum .complex E n (u i) :=
    (optimum_tendsto .complex E (hu i).le).eventually_const_le
      ((sub_lt_self _ (hu i)).trans_le (soft_le_envelope .complex E (hu i)))
  choose a ha using fun i => eventually_atTop.1 (hs i)
  obtain ⟨j,hj,he,_⟩ := slow_index a
  choose P hp hq using fun n => optimum_attained .complex E n (hu (j n)).le
  refine ⟨u ∘ j,P,ht.comp hj,hp,?_⟩
  filter_upwards [hj.eventually (eventually_ge_atTop 1)] with n hn
  rw [hq]
  exact ha (j n) n ((Nat.le_mul_of_pos_left _ hn).trans (he n))

end BoundaryDomains.Free
