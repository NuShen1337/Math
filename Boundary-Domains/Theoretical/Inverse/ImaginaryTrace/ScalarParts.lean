import Statement.Inverse.ImaginaryTrace.MomentList
import Theoretical.Inverse.MomentAverage.FactorExpression
import Theoretical.Inverse.TraceMetric.TracePair

/-! # Both trace components as rational expressions with one central variable -/

noncomputable section
namespace BoundaryDomains.Moment

open Filter Topology Program Tracial RankRing
open scoped Classical ComplexOrder

variable {ι κ R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
variable {X : ι → R} {ε t : ℚ}

theorem ring_component (Y : Option ι → R) (hy : Y none = algebraMap ℂ R Complex.I)
    (h : Expr ι) (b : Bool) :
    let a := ringValue (algebraMap ℂ R) (Y ∘ some) h
    ringValue (algebraMap ℂ R) Y (component h b) =
      if b then (-Complex.I/2) • (a-star a) else ((1:ℂ)/2) • (a+star a) := by
  cases b
  · simp only [component,realComponent,Bool.false_eq_true,ite_false,ringValue,ring_rename,
      Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Algebra.smul_def]
  · simp only [component,imaginary,ite_true,ringValue,hy,ring_rename,Rat.cast_div,Rat.cast_neg,
      Rat.cast_one,Rat.cast_ofNat,map_neg,map_one,neg_one_mul,← map_mul,
      ← Algebra.smul_def,sub_eq_add_neg]
    congr 1
    ring

theorem component_number (a : ℂ) (b : Bool) :
    (if b then (-Complex.I/2) * (a-star a) else ((1:ℂ)/2) * (a+star a)) =
      (part a b:ℂ) := by
  cases b <;> apply Complex.ext <;> simp [part] <;> ring

theorem factored_components (F : FiniteFactor τ) (Y : Option ι → R)
    (hy : Y none = algebraMap ℂ R Complex.I) (h : Expr ι) (b : Bool) :
    let L := ringValue (algebraMap ℂ R) Y (component h b)
    star L = L ∧ τ L = (part (τ (ringValue (algebraMap ℂ R) (Y ∘ some) h)) b:ℂ) := by
  dsimp only
  rw [ring_component Y hy]
  refine ⟨?_,?_⟩
  · split
    · rw [F.star_scale,star_sub,star_star,
        show star (-Complex.I/2) = -(-Complex.I/2) by simp [neg_div],neg_smul,← smul_neg,neg_sub]
    · rw [F.star_scale,star_add,star_star,add_comm]
      simp
  · rw [← component_number]
    split
    · rw [F.linear,F.trace_sub,F.adjoint]
    · rw [F.linear,F.additive,F.adjoint]

theorem factor_i (F : FiniteFactor τ) :
    algebraMap ℂ R Complex.I ∈ unitary R ∧
    algebraMap ℂ R Complex.I * algebraMap ℂ R Complex.I = -1 := by
  have he : algebraMap ℂ R Complex.I * algebraMap ℂ R Complex.I = -1 := by
    rw [← map_mul,Complex.I_mul_I,map_neg,map_one]
  have hs : star (algebraMap ℂ R Complex.I) = -algebraMap ℂ R Complex.I := by
    rw [F.scalarStar,Complex.star_def,Complex.conj_I,map_neg]
  exact ⟨⟨by rw [hs,neg_mul,he,neg_neg],by rw [hs,mul_neg,he,neg_neg]⟩,he⟩

end BoundaryDomains.Moment
