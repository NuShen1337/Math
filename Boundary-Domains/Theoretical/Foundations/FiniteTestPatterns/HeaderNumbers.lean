import Theoretical.Foundations.FiniteTestPatterns.PatternRegister
import Theoretical.Foundations.FiniteTestFormula.HeaderScan

/-! # The row count and width are computed from the two unary fields -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template Effective
open FiniteTest hiding Test
open scoped Classical

variable {A W I : Type} {S : Frame A} {x y z : A → ℕ}

variable [Fintype W] [Fintype I] (p : BoundedList I W)

theorem BoundedList.read_count : unaryAt p.tape 0 = p.count := by
  rw [tape,List.append_assoc]
  exact read_after [] _ _

theorem BoundedList.read_vars : unaryAt p.tape (p.count+1) = p.vars := by
  rw [tape,← unit_length]
  exact read_after _ _ _

theorem count_known : Quick (base (listInput I W).word) BoundedList.count :=
  (read_unary (Quick.const 0)).ext (fun _ => BoundedList.read_count _)

theorem vars_known : Quick (base (listInput I W).word) BoundedList.vars :=
  (read_unary count_known.succ).ext (fun _ => BoundedList.read_vars _)

theorem width_known : Quick (base (listInput I W).word) BoundedList.width :=
  (Quick.const _).add ((Quick.const _).mul vars_known)

theorem read_at (i : ℕ) : (listInput I W).read p i = p.atRow i := by
  apply Fin.ext
  change i % Fintype.card (Fin p.count) = i % p.count
  rw [Fintype.card_fin]

end BoundaryDomains.Bounded
