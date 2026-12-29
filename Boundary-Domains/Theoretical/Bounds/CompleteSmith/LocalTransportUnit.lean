import Statement.Bounds.CompleteSmith.SortedPivots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Theoretical.Bounds.LocalIndex.LocalQuotient
import Theoretical.Bounds.Smith.MaxPole

/-! # Transporting unimodular changes through denominator clearing -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical Matrix
variable {d r p n : ℕ} {A : Block ℤ r d} {B : Block ℤ d r} {T : Block ℚ d d}

variable [Fact p.Prime]

theorem transport_unit (p : ℕ) [Fact p.Prime] (U : (Block ℤ d d)ˣ) :
    ∃ V : (Block ℤ_[p] d d)ˣ,
      V.val.map PadicInt.Coe.ringHom = U.val.map (Int.castRingHom ℚ_[p]) := by
  refine ⟨Units.map ((Int.castRingHom ℤ_[p]).mapMatrix.toMonoidHom) U,?_⟩
  ext i j
  change ((U.val i j : ℤ_[p]) : ℚ_[p]) = ↑(U.val i j)
  exact PadicInt.coe_intCast _

theorem transfer_den (p : ℕ) [Fact p.Prime] (T : Block ℚ d d) :
    T.map (Rat.castHom ℚ_[p]) = (T.den : ℚ_[p])⁻¹ • T.num.map (Int.castRingHom ℚ_[p]) := by
  have ht := congrArg (fun Q : Block ℚ d d => Q.map (Rat.castHom ℚ_[p])) T.inv_denom_smul_num
  refine ht.symm.trans ?_
  ext i j
  simp

theorem transfer_pivots (p : ℕ) [Fact p.Prime] (a : Fin d → ℤ)
    (U V : (Block ℤ d d)ˣ) (h : U.val * T.num * V.val = diagonal a) :
    ∃ X Y : (Block ℤ_[p] d d)ˣ,
      X.val.map PadicInt.Coe.ringHom * T.map (Rat.castHom ℚ_[p]) *
        Y.val.map PadicInt.Coe.ringHom =
        diagonal (fun i => (a i : ℚ_[p]) / T.den) := by
  obtain ⟨X,hx⟩ := transport_unit p U
  obtain ⟨Y,hy⟩ := transport_unit p V
  refine ⟨X,Y,?_⟩
  rw [hx,hy,transfer_den,Matrix.mul_smul,Matrix.smul_mul,← Matrix.map_mul,
    ← Matrix.map_mul,h,map_diag]
  ext i j
  by_cases he : i = j <;> simp [he,div_eq_mul_inv,mul_comm]

end BoundaryDomains.Bounds.LocalIndex
