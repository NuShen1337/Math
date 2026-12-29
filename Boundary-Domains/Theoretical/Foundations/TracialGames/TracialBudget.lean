import Theoretical.Foundations.TracialGames.TraceDensity
import Theoretical.Foundations.GamePerfect.TracialLoss

/-! # The acceptance and rejection operators sum to the identity -/

noncomputable section
namespace BoundaryDomains.Effective

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

open Saturation

variable {m n d k : ℕ} {A : StarSubalgebra ℂ (Square d)} {G : Arena m n}

theorem rejection_mem {M : Strategy m n d} (h : ∀ x a, M x a ∈ A) (G : Arena m n) :
    rejection G M ∈ A := by
  refine A.sum_mem fun x _ => A.sum_mem fun y _ => A.smul_mem ?_ (G.weight x y : ℂ)
  refine A.sum_mem fun a _ => A.sum_mem fun b _ => ?_
  split
  · exact A.mul_mem (h _ _) (h _ _)
  · exact A.zero_mem

theorem rejection_trace (G : Arena m n) (M : Strategy m n d) :
    (rejection G M).trace.re / d = G.loss M := by
  simp only [rejection,trace_sum,Complex.re_sum,trace_smul,smul_eq_mul,
    Complex.mul_re,Complex.ratCast_re,Complex.ratCast_im,zero_mul,sub_zero,
    Arena.loss,Arena.lossAt,Finset.sum_div,mul_div_assoc]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp [Arena.cost,apply_ite]

theorem rejection_restrict {M : Strategy m n d} {U : Block ℂ d k}
    (h : ∀ x a, U*Uᴴ*(M x a*U) = M x a*U) (G : Arena m n) :
    rejection G (fun x a => Uᴴ*M x a*U) = Uᴴ * rejection G M * U := by
  simp only [rejection,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split
  · exact preserves_product (h y b) _
  · rw [Matrix.mul_zero,Matrix.zero_mul]

theorem acceptance_add_rejection (G : Arena m n) {M : Strategy m n d} (hm : Measurement M) :
    acceptance G M + rejection G M = 1 := by
  have hw : (∑ x, ∑ y, (G.weight x y:ℂ)) = 1 := by exact_mod_cast G.total
  have ht (x y : Fin m) : (∑ a, ∑ b, M x a * M y b) = 1 := by
    simp only [← Matrix.mul_sum,hm.full,Matrix.mul_one]
  conv_rhs => rw [← one_smul ℂ (1 : Square d),← hw,Finset.sum_smul]
  simp only [acceptance,rejection,← sum_add_distrib,← smul_add, Finset.sum_smul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← ht x y]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split <;> simp

theorem FiniteTrace.total (τ : FiniteTrace A) {M : Strategy m n d} (hm : Measurement M)
    (ha : acceptance G M ∈ A) (hr : rejection G M ∈ A) :
    (τ.value ⟨acceptance G M,ha⟩).re + (τ.value ⟨rejection G M,hr⟩).re = 1 := by
  have he : (⟨acceptance G M,ha⟩ : A) + ⟨rejection G M,hr⟩ = 1 :=
    Subtype.ext (acceptance_add_rejection G hm)
  rw [← Complex.add_re,← map_add,he,τ.unit,Complex.one_re]

theorem finiteScore_iff {o : Bool} {s t : ℝ} (h : s+t=1) :
    finiteScore G o s ↔ finitePlay G o t := by
  constructor
  · rintro ⟨d,hd,B,τ,M,hm,hi,hc,ha,hs⟩
    have hr := rejection_mem hi G
    refine ⟨d,hd,B,τ,M,hm,hi,hc,hr,?_⟩
    linarith [τ.total hm ha hr]
  · rintro ⟨d,hd,B,τ,M,hm,hi,hc,hr,ht⟩
    have ha : acceptance G M ∈ B := by
      rw [eq_sub_of_add_eq (acceptance_add_rejection G hm)]
      exact B.sub_mem B.one_mem hr
    refine ⟨d,hd,B,τ,M,hm,hi,hc,ha,?_⟩
    linarith [τ.total hm ha hr]

theorem fullSync_iff (G : Arena m n) :
    fullSync G ↔ ∀ t : ℝ, 0 < t → finitePlay G false t := by
  exact forall_congr' fun t => imp_congr_right fun _ => finiteScore_iff (by ring)

end BoundaryDomains.Effective
