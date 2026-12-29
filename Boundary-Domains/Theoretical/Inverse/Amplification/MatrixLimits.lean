import Theoretical.Inverse.Amplification.MatrixEntries

/-! # Completeness of the matrix unit ball in trace length -/

noncomputable section
namespace BoundaryDomains.Tracial

open scoped Classical

open Finset Matrix Filter Topology

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
  {K : Type} [Fintype K]

theorem FiniteFactor.limit_sum (F : FiniteFactor τ) {I : Type} (s : Finset I)
    (X : I → ℕ → R) (A : I → R) (h : ∀ i, LimitTwo τ (X i) (A i)) :
    LimitTwo τ (fun n => ∑ i ∈ s, X i n) (∑ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using F.limit_const 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add F ih

theorem FiniteFactor.matrix_limit (F : FiniteFactor τ)
    {X : ℕ → Matrix K K R} {A : Matrix K K R}
    (h : ∀ i j, LimitTwo τ (fun n => X n i j) (A i j)) :
    Tendsto (fun n => squareTwo (matrixTrace τ K) (X n))
      atTop (𝓝 (squareTwo (matrixTrace τ K) A)) := by
  simp only [F.matrix_energy]
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => ?_)
  exact tendsto_finsetSum _ fun j _ => (h i j).square F

theorem FiniteFactor.matrix_limit_ball (F : FiniteFactor τ)
    {X : ℕ → Matrix K K R} {A : Matrix K K R}
    (hb : ∀ n, InBall (matrixTrace τ K) (X n))
    (h : ∀ i j, LimitTwo τ (fun n => X n i j) (A i j)) :
    InBall (matrixTrace τ K) A := by
  intro Y
  have hl : ∀ i j, LimitTwo τ (fun n => (X n * Y) i j) ((A*Y) i j) := by
    intro i j
    simp only [Matrix.mul_apply]
    exact F.limit_sum univ (fun k n => X n i k * Y k j) (fun k => A i k * Y k j)
      (fun k => (h i k).mul_right F (Y k j))
  exact le_of_tendsto (F.matrix_limit (X := fun n => X n * Y) hl)
    (Eventually.of_forall fun n => hb n Y)

theorem FiniteFactor.matrix_complete [Nonempty K] (F : FiniteFactor τ) :
    TwoComplete (matrixTrace τ K) := by
  intro X hb hc
  choose a _ha hu using fun i j => F.ball_limit
    (fun n => F.matrix_entry_ball (hb n) i j) (F.matrix_entry_cauchy hc i j)
  let A := Matrix.of a
  refine ⟨A,F.matrix_limit_ball hb hu,?_⟩
  have hz : ∀ i j, LimitTwo τ (fun n => (X n-A) i j) ((0 : Matrix K K R) i j) := by
    intro i j
    simpa only [A,Matrix.sub_apply,Matrix.of_apply,Matrix.zero_apply,sub_self] using
      (hu i j).sub F (F.limit_const (a i j))
  have ht := F.matrix_limit (X := fun n => X n-A) (A := 0) hz
  rw [(F.matrix_faithful _).mpr rfl] at ht
  exact ht

end BoundaryDomains.Tracial
