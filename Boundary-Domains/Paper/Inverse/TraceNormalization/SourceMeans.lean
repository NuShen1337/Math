import Paper.Inverse.TraceNormalization.TraceLimitsRank
import Theoretical.Inverse.TraceNormalization.ImageBound

/-! # Normalized trace descends to the bounded image of a rank representation -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower} {A B : D.Rows} {w : ℂ}
variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ} {φ : R →+* D.Space}

theorem mean_adj {d : ℕ} (U : Square d) : mean Uᴴ = star (mean U) := by
  simp [mean,trace_conjTranspose]

theorem mean_scale {d : ℕ} (z : ℂ) (U : Square d) : mean (z • U) = z * mean U := by
  simp [mean,trace_smul,mul_div_assoc]

theorem source_mean_functional (F : FiniteFactor τ) (hφ : PreservesStar φ) :
    ∃ σ : R →+ ℂ, ∀ a A, D.reduce A = φ a → D.controlled A →
      Tendsto (fun i => mean (A i)) (D.ω : Filter D.index) (𝓝 (σ a)) := by
  choose U hU hc using bounded_representative F hφ
  choose s hl using fun a => controlled_mean_limit (hc a)
  have ht (a : R) (A : D.Rows) (ha : D.reduce A = φ a) (hb : D.controlled A) :
      Tendsto (fun i => mean (A i)) (D.ω : Filter D.index) (𝓝 (s a)) :=
    controlled_mean_congr (hc a) hb ((hU a).trans ha.symm) (hl a)
  have hz : s 0 = 0 := by
    apply tendsto_nhds_unique (ht 0 0 (by rw [map_zero,map_zero]) (Tower.controlled.zero D))
    simp [mean]
  have hadd (a b : R) : s (a+b) = s a + s b := by
    apply tendsto_nhds_unique (ht _ (U a + U b) (by rw [map_add,hU,hU,map_add])
      ((hc a).add (hc b)))
    exact ((hl a).add (hl b)).congr (fun i => by simp only [Pi.add_apply,mean,trace_add,add_div])
  exact ⟨⟨⟨s,hz⟩,hadd⟩,ht⟩

variable {σ : R →+ ℂ}

theorem source_mean_properties (F : FiniteFactor τ) (hφ : PreservesStar φ)
    (hi : φ (algebraMap ℂ R Complex.I) = algebraMap ℂ D.Space Complex.I)
    (hσ : ∀ a A, D.reduce A = φ a → D.controlled A →
      Tendsto (fun i => mean (A i)) (D.ω : Filter D.index) (𝓝 (σ a))) (x : R) :
    0 ≤ (σ (star x*x)).re ∧ σ (star x) = star (σ x) ∧
      σ (Complex.I • x) = Complex.I * σ x := by
  obtain ⟨U,hU,hc⟩ := bounded_representative F hφ x
  have hx := hσ x U hU hc
  refine ⟨?_,?_,?_⟩
  · have ht := hσ (star x*x) (star U*U) (by rw [map_mul,← reduce_star,hU,map_mul,hφ])
      (hc.adj.mul hc)
    apply ge_of_tendsto ((Complex.continuous_re.tendsto _).comp ht)
    exact Eventually.of_forall fun i => (hs_nonneg (U i)).trans_eq (hs_mean_re (U i))
  · apply tendsto_nhds_unique (hσ (star x) (star U) (by rw [← reduce_star,hU,hφ]) hc.adj)
    exact hx.star.congr fun i => (mean_adj (U i)).symm
  · have he : D.reduce (Complex.I • U) = φ (Complex.I • x) := by
      rw [Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,hi,hU]
      rfl
    apply tendsto_nhds_unique (hσ _ _ he (hc.scale _))
    exact (hx.const_mul Complex.I).congr fun i => (mean_scale _ _).symm

end BoundaryDomains.RankRing
