import Statement.Inverse.AverageOrders.MultiplierData
import Theoretical.Inverse.Forms.RepeatMap
import Theoretical.Inverse.Averages.TwoPhases

/-! # A complex contraction is a mean without increasing its dimension -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix
open scoped Matrix.Norms.L2Operator Classical Matrix ComplexOrder ComplexConjugate

variable {d k m n : ℕ} {F : Coeff} {c : ℚ}

theorem repeat_unitary (k : ℕ) {U : Square d} (hu : U ∈ unitary (Square d)) :
    repeatMap k U ∈ unitary (Square (d*k)) := by
  suffices (repeatMap k U)ᴴ * repeatMap k U = 1 from ⟨this,mul_eq_one_comm.mp this⟩
  rw [← repeat_star,← repeat_mul,show Uᴴ*U = 1 from hu.1,repeat_one]

theorem complex_average : AverageOrder .complex 1 := by
  intro m _ C _ hn
  obtain ⟨U,V,he⟩ := Program.two_phases hn
  refine ⟨⟨_,repeat_unitary 1 U.property⟩,⟨_,repeat_unitary 1 V.property⟩,
    fun _ _ => trivial,fun _ _ => trivial,?_⟩
  change repeatMap 1 U.val + repeatMap 1 V.val = _
  rw [two_smul] at he
  rw [two_smul,repeat_eq,repeat_eq,repeat_eq,← map_add,he,map_add]

end BoundaryDomains.Factor
