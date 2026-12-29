import Statement.Inverse.Shared.SharedData
import Theoretical.Inverse.Division.DivisionEval
import Theoretical.Inverse.Programs.ProgramPrice
import Theoretical.Foundations.GroupActions.MetricStep

/-! # Reading the five sites and their two common residuals -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

open Forms

theorem eval_defect (X : Table V d) (e : Expr V) :
    eval X (defectExpr e) = defect (eval X e) := by
  simp [defectExpr,eval,eval_difference,defect]

theorem eval_sum (X : Table V d) (L : List (Expr V)) :
    eval X (listSum L) = (L.map (eval X)).sum := by
  induction L with
  | nil => simp [listSum,eval]
  | cons f L ih => simp [listSum,eval] at ih ⊢; exact ih

theorem eval_family [Fintype J] (X : Table V d) (L : J → Expr V) :
    eval X (listSum (univ.toList.map L)) = ∑ i, eval X (L i) := by
  rw [eval_sum,List.map_map,Finset.sum_map_toList]
  rfl

theorem resolved_power (U : Frame d) (a : Fin d → ℝ) (i : ℕ) :
    resolve U a ^ i = resolve U (fun k => a k ^ i) := by
  induction i with
  | zero => simp [resolve_one]
  | succ i ih => simp only [pow_succ,ih,resolve_mul]

theorem resolved_sum (U : Frame d) (s : Finset J) (f : J → Fin d → ℝ) :
    ∑ j ∈ s, resolve U (f j) = resolve U (fun k => ∑ j ∈ s, f j k) := by
  induction s using Finset.induction_on with
  | empty => simp [resolve_const]
  | @insert i s hi ih => simp only [sum_insert hi,ih,resolve_add]

theorem eval_plug (X : Table V d) (e : Expr V) (g : Polynomial ℚ)
    (U : Frame d) (a : Fin d → ℝ) (he : eval X e = resolve U a) :
    eval X (plug g e) = resolve U (fun k => Polynomial.aeval (a k) g) := by
  rw [plug,eval_sum,List.map_map,Finset.sum_map_toList]
  simp only [Function.comp_apply,eval,eval_power,he,resolved_power,Matrix.smul_mul,Matrix.one_mul,
    Polynomial.aeval_def,Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  rw [← resolved_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← resolve_mul,resolve_const,Matrix.smul_mul,Matrix.one_mul]
  simp [eval,eval_power,he,resolved_power]

theorem central_value (a : IntervalTest) (X : Table SharedVar d) :
    eval X (centralTest a) =
      (a.lo:ℂ) • (1 : Square d) + ((a.hi-a.lo:ℚ):ℂ) • defect (X (.inr false)) := by
  simp [centralTest,eval,eval_defect]

theorem site_value (X : Table SharedVar d) (i : Fin 5) :
    eval X (siteTest i) = defect (X (.inl i)) := by
  rw [siteTest,eval_defect,eval]

theorem shared_charge (a : IntervalTest) (X : Table SharedVar d) :
    numerator (shared a) 0 X = (∑ i : Fin 5, (defect (X (.inl i))).rank) +
      (5 * (eval X (plug a.poly (centralTest a)) - defect (X (.inr true))).rank +
      5 * ((∑ i : Fin 5, defect (X (.inl i))) - eval X (centralTest a)).rank) := by
  rw [numerator,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [shared,site_value,eval_difference,eval_defect,eval,eval_family,badCount_at_zero,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

end BoundaryDomains.Program
