import Statement.Inverse.Programs.ProgramData
import Theoretical.Foundations.Corners.CornerRead

/-! # Uniform polynomial estimates and compactness of fixed-order tuples -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

variable {V J : Type*} {d : ℕ} {F : Coeff} {L : J → Expr V}
  {t s : ℝ} {X : Table V d}

theorem feasible_identity (F : Coeff) (d : ℕ) : Feasible F (fun _ : V => (1 : Square d)) := by
  exact fun _ => ⟨one_mem _,fun i j => admits_one_matrix F i j⟩

theorem Feasible.norm (h : Feasible F X) (i : V) : ‖X i‖ ≤ 1 := by
  exact frame_contraction (Unitary.mem_iff.mp (h i).1).1

theorem eval_bound (h : Feasible F X) (f : Expr V) : ‖eval X f‖ ≤ weight f := by
  induction f with
  | var i => exact h.norm i
  | const q =>
    rw [eval,weight,norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (projection_one d).norm_le_one
  | add f g hf hg => exact (norm_add_le _ _).trans (add_le_add hf hg)
  | mul f g hf hg =>
    exact (norm_mul_le _ _).trans (mul_le_mul hf hg (norm_nonneg _) ((norm_nonneg _).trans hf))
  | adj f hf => rwa [eval,l2_opNorm_conjTranspose,weight]

theorem eval_continuous (d : ℕ) (f : Expr V) :
    Continuous (fun X : Table V d => eval X f) := by
  induction f with
  | var i => exact continuous_apply _
  | const q => exact continuous_const
  | add f g hf hg => exact hf.add hg
  | mul f g hf hg => exact hf.mul hg
  | adj f hf => exact hf.star

theorem feasible_limit {A : ℕ → Table V d} (ha : ∀ n, Feasible F (A n))
    (h : Tendsto A atTop (𝓝 X)) : Feasible .complex X := by
  intro i
  refine ⟨Unitary.mem_iff.mpr ⟨?_,?_⟩,fun _ _ => trivial⟩
  · have hi := tendsto_pi_nhds.mp h i
    exact tendsto_nhds_unique (hi.star.mul hi)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
        (Unitary.mem_iff.mp (ha n i).1).1.symm))
  · have hi := tendsto_pi_nhds.mp h i
    exact tendsto_nhds_unique (hi.mul hi.star)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
        (Unitary.mem_iff.mp (ha n i).1).2.symm))

theorem compact_tuple [Fintype V] {A : ℕ → Table V d} (ha : ∀ n, Feasible F (A n)) :
    ∃ X : Table V d, Feasible .complex X ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (A ∘ φ) atTop (𝓝 X) := by
  have hb (n) : A n ∈ Metric.closedBall (0 : Table V d) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact (ha n).norm
  obtain ⟨X,_,φ,hφ,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  exact ⟨X,feasible_limit (A := A ∘ φ) (fun n => ha (φ n)) ht,φ,hφ,ht⟩

end BoundaryDomains.Program
