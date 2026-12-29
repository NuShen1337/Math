import Theoretical.Inverse.AlgebraicInput.ShiftIsolation
import Statement.Inverse.AlgebraicInput.CertifiedList
import Theoretical.Inverse.Shared.SharedTrace

/-! # Correctness of dense lists at each matrix and threshold -/

noncomputable section
namespace BoundaryDomains.Isolator

open Filter Topology Program Forms CodeGraph
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {A : Data} {c : Test} {x : ℝ} {d : ℕ} {F : Coeff} {X : Table SharedVar d}

theorem eval_dense (X : Table SharedVar d) (e : Expr SharedVar) (q : Coefs)
    (U : Frame d) (a : Fin d → ℝ) (he : eval X e = resolve U a) :
    eval X (rationalPlug q e) =
      resolve U (fun k => (scale q:ℝ)⁻¹ * Polynomial.aeval (a k) (poly q)) := by
  rw [rationalPlug,eval,eval,eval_sum,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,aeval_poly]
  rw [← resolve_mul,resolve_const,← resolved_sum]
  congr 1
  · simp
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← resolve_mul,resolve_const]
  simp [eval,eval_power,he,resolved_power]

theorem row_value (h : Isolates (interval c) x) (hX : Feasible F X) (j : SharedRow) :
    eval X (rows c j) = eval X (shared (interval c) j) := by
  rcases j with i|i|i
  · rfl
  · obtain ⟨U,a,he,_⟩ := central_spectrum (interval c) h hX
    rw [rows,shared,eval_difference,eval_difference,
      eval_plug X _ _ U a he,eval_dense X (center c) c.q U a he]
    simp only [interval_eval]
  · rw [rows,shared,eval_difference,eval_difference,eval_family,eval_sum,
      List.map_ofFn,List.sum_ofFn]
    rfl

theorem row_charge (h : Isolates (interval c) x) (hX : Feasible F X) (z : ℝ) :
    numerator (rows c) z X = numerator (shared (interval c)) z X := by
  exact Finset.sum_congr rfl (fun j _ => congrArg (fun Y => badCount Y z) (row_value h hX j))

theorem row_price (h : Isolates (interval c) x) (F : Coeff) (d : ℕ) (z : ℝ) :
    price F (rows c) d z = price F (shared (interval c)) d z := by
  obtain ⟨X,hX,he⟩ := price_attained F (rows c) d z
  obtain ⟨Y,hY,hf⟩ := price_attained F (shared (interval c)) d z
  rw [row_charge h hX] at he
  rw [← row_charge h hY] at hf
  exact le_antisymm ((price_le _ z hY).trans_eq hf) ((price_le _ z hX).trans_eq he)

theorem row_infimum (h : Isolates (interval c) x) (F : Coeff) :
    best F (rows c) 0 = best F (shared (interval c)) 0 := by
  simp only [best,row_price h]

end BoundaryDomains.Isolator
