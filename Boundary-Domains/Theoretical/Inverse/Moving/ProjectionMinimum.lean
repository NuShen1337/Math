import Theoretical.Inverse.Spectra.SpectralOrder
import Statement.Inverse.Profiles.ComparisonData

/-! # A norm-one eigenprojection and compactness at a repeated eigenvalue -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem projection_at (hA : A.IsHermitian) (i : Fin d) :
    ∃ P : Square d, IsProjection P ∧ ‖P‖ = 1 ∧ A*P = values hA i • P := by
  let U := hA.eigenvectorUnitary
  let P := band U {i}
  have hp : IsProjection P := band_projection _ _
  refine ⟨P,hp,?_,?_⟩
  · have hr : P.rank = 1 := by rw [show P = band U {i} from rfl,band_rank,card_singleton]
    have hn : P ≠ 0 := fun h => by rw [h,rank_zero] at hr; omega
    have he := Matrix.l2_opNorm_conjTranspose_mul_self P
    rw [hp.hermitian,hp.idem] at he
    nlinarith [norm_pos_iff.mpr hn]
  · conv_lhs => lhs; rw [represent hA]
    change form U (values hA) * band U {i} = values hA i • band U {i}
    rw [band,← form_mul,← form_real]
    apply congrArg (form U)
    funext j
    by_cases hj : j = i <;> simp [hj]

theorem projection_limit {u : ℕ → Square d} (hu : Tendsto u atTop (𝓝 P))
    (hp : ∀ n, IsProjection (u n)) (hn : ∀ n, ‖u n‖ = 1) :
    IsProjection P ∧ ‖P‖ = 1 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact tendsto_nhds_unique hu.star (hu.congr' (Eventually.of_forall
      fun i => (hp i).hermitian.symm))
  · exact tendsto_nhds_unique (hu.mul hu) (hu.congr' (Eventually.of_forall
      fun i => (hp i).idem.symm))
  · exact tendsto_nhds_unique hu.norm (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => (hn i).symm))

theorem unit_subsequence (u : ℕ → Square d) (h : ∀ i, ‖u i‖ = 1) :
    ∃ P : Square d, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 P) := by
  have hu : ∀ i, u i ∈ Metric.closedBall (0 : Square d) 1 :=
    fun i => by simp [Metric.mem_closedBall,h i]
  obtain ⟨P,_,σ,hσ,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hu
  exact ⟨P,σ,hσ,ht⟩

end BoundaryDomains.Clock.Curve
