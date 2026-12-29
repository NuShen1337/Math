import Statement.Bounds.GramTree.SharpTree
import Theoretical.Foundations.Coefficients.FieldArithmetic

/-! # Explicit vectors attaining the four coordinate bounds -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

theorem length_witness (F : Coeff) :
    ∃ U : Block ℂ (1+extra F) 1, Entries F U ∧ Uᴴ*U = (7:ℂ) • (1 : Square 1) := by
  cases F
  · let U : Block ℂ 4 1 := of fun i _ => (![2,1,1,1] : Fin 4 → ℂ) i
    refine ⟨U,fun i _ => ?_,?_⟩
    · change Fin 4 at i
      fin_cases i
      · exact ⟨2,by norm_num [U]⟩
      all_goals exact Coeff.rational.one
    change Uᴴ*U = (7:ℂ) • (1 : Square 1)
    ext i j
    fin_cases i; fin_cases j
    norm_num [U,Matrix.mul_apply,Fin.sum_univ_succ,map_ofNat]
  · let U : Block ℂ 2 1 := of fun i _ => (![2+Complex.I,1+Complex.I] : Fin 2 → ℂ) i
    refine ⟨U,fun i _ => ?_,?_⟩
    · change Fin 2 at i
      fin_cases i
      · exact ⟨2,1,by norm_num [U]⟩
      · exact ⟨1,1,by norm_num [U]⟩
    change Uᴴ*U = (7:ℂ) • (1 : Square 1)
    ext i j
    fin_cases i; fin_cases j
    norm_num [U,Matrix.mul_apply,Fin.sum_univ_succ,map_ofNat]
    ring_nf
    norm_num [Complex.I_sq]
  all_goals
    refine ⟨(of fun _ _ => ((Real.sqrt 7 : ℝ):ℂ)),fun _ _ => ?_,?_⟩
    · simp [Coeff.admits]
    ext i j
    fin_cases i; fin_cases j
    norm_num [Matrix.mul_apply,extra,← Complex.ofReal_mul]

end BoundaryDomains.Bounds.Bag
