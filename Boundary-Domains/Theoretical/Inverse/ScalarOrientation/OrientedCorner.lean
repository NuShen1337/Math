import Theoretical.Inverse.ScalarOrientation.SignMap
import Theoretical.Inverse.ScalarOrientation.MatrixConjugation
import Theoretical.Inverse.MixedMoments.SignCorner
import Theoretical.Inverse.RankScalars.AlgebraicFix

/-! # One large corner fixes every complex algebraic coefficient simultaneously -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower}

theorem choose_orientation {J : D.Space} (hj : J ∈ unitary D.Space) (hs : J*J = -1) :
    ∃ F : FrameChoice D,
      (J*D.reduce F.projection = Complex.I • D.reduce F.projection ∨
        J*D.reduce F.projection = (-Complex.I) • D.reduce F.projection) ∧
      ∀ X : D.Space, Commute J X → Commute (D.reduce F.projection) X := by
  obtain ⟨ha,hb,hc,hd⟩ := Moment.sign_projection hj hs
  obtain ⟨P,hP,hp⟩ := projection_rows ha hb
  obtain ⟨F,hF|hF⟩ := larger_frame hp
  · exact ⟨F,by rw [hF,hP]; exact ⟨.inl hc,hd⟩⟩
  · have hj' : -J ∈ unitary D.Space :=
      ⟨by rw [star_neg,neg_mul_neg,hj.1],by rw [star_neg,neg_mul_neg,hj.2]⟩
    obtain ⟨_,_,hn,hm⟩ := Moment.sign_projection hj' (by rw [neg_mul_neg,hs])
    have he : 1 - D.reduce P = (2:ℂ)⁻¹ • (1 + (-Complex.I) • (-J)) := by
      rw [hP,sub_eq_iff_eq_add',← smul_add,smul_neg,add_add_add_comm,
        add_neg_cancel,add_zero,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
    refine ⟨F,?_⟩
    rw [hF,he]
    refine ⟨.inr ?_,fun X hX => hm X hX.neg_left⟩
    rw [neg_mul] at hn
    rw [neg_smul Complex.I ((2:ℂ)⁻¹ • (1 + (-Complex.I) • (-J))),← hn,neg_neg]

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {φ : R →+* D.Space}

theorem orient_imaginary (hφ : PreservesStar φ)
    (hstar : ∀ z, star (algebraMap ℂ R z) = algebraMap ℂ R (star z)) :
    ∃ (F : FrameChoice D) (bar : Bool) (ψ : R →+* F.target.Space), PreservesStar ψ ∧
      (∀ x A, D.reduce A = φ x → ψ x = F.target.reduce (F.oriented bar A)) ∧
      ψ (algebraMap ℂ R Complex.I) = algebraMap ℂ F.target.Space Complex.I := by
  let J := algebraMap ℂ R Complex.I
  have hs : J * J = -1 := by
    unfold J
    rw [← map_mul,Complex.I_mul_I,map_neg,map_one]
  have hu : J ∈ unitary R := by
    have hJ : star J = -J := by
      unfold J
      rw [hstar,Complex.star_def,Complex.conj_I,map_neg]
    exact ⟨by rw [hJ,neg_mul,hs,neg_neg],by rw [hJ,mul_neg,hs,neg_neg]⟩
  obtain ⟨F,hF,hc⟩ := choose_orientation (unitary_map φ hφ hu)
    (by rw [← map_mul,hs,map_neg,map_one])
  obtain ⟨ρ,hρ,hr⟩ := F.compress_map hφ fun x => hc (φ x)
    (Commute.map (show Commute J x from Algebra.commutes _ _) φ)
  obtain ⟨A,hA⟩ := reduce_onto D (φ J)
  rcases hF with hF|hF
  · refine ⟨F,false,ρ,hρ,hr,?_⟩
    rw [hr J A hA]
    exact F.read_scalar A _ (by rw [hA]; exact hF)
  · obtain ⟨σ,hσ,hg,hs'⟩ := conjugation_map F.target
    refine ⟨F,true,σ.comp ρ,fun x => by rw [RingHom.comp_apply,hρ,hσ,RingHom.comp_apply],?_,?_⟩
    · intro x B hB
      rw [RingHom.comp_apply,hr x B hB,hg]
      rfl
    · rw [RingHom.comp_apply,hr J A hA,F.read_scalar A (-Complex.I) (by rw [hA]; exact hF),
        hs',star_neg,Complex.star_def,Complex.conj_I,neg_neg]

theorem normalized_corner (hφ : PreservesStar φ)
    (hstar : ∀ z, star (algebraMap ℂ R z) = algebraMap ℂ R (star z)) :
    ∃ (F : FrameChoice D) (bar : Bool) (ψ : R →+* F.target.Space), PreservesStar ψ ∧
      (∀ x A, D.reduce A = φ x → ψ x = F.target.reduce (F.oriented bar A)) ∧
      ∀ z, IsAlgebraic ℚ z → ψ (algebraMap ℂ R z) = algebraMap ℂ F.target.Space z := by
  obtain ⟨F,b,ψ,hψ,hr,hi⟩ := orient_imaginary hφ hstar
  refine ⟨F,b,ψ,hψ,hr,fun z hz => algebraic_fixed (c := ψ.comp (algebraMap ℂ R)) ?_ hi hz⟩
  intro a
  rw [RingHom.comp_apply,← hstar,hψ,RingHom.comp_apply]

end BoundaryDomains.RankRing
