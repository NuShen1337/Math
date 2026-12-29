import Statement.Foundations.Busy.BusyFamilyData
import Theoretical.Foundations.EffectiveGraphs.GraphJoin
import Theoretical.Foundations.EffectiveGraphs.RepeatRun
import Theoretical.Foundations.Oracle.Halting
import Theoretical.Foundations.Oracle.RatRules

/-! # Computable base and padded graphs -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Saturation

variable {F : Samples}

theorem Samples.N_eq (F : Samples) (e : ℕ) :
    F.N e = 8*(F.table e).n + (8*F.m e-3) := by
  simp [Samples.N,baseSize]

theorem Uniform.size (h : Uniform F) : Run Zero F.N := by
  exact (((Run.const 8).nmul h.graph.order).nadd
    (((Run.const 8).nmul h.count).nsub (.const 3))).ext (fun e => (F.N_eq e).symm)

theorem Uniform.base (h : Uniform F) : Run Zero F.core := by
  exact (h.graph.copies (.const 8)).join
    (((Run.const 8).nmul h.count).nsub (.const 3)).empty

theorem Uniform.padded (h : Uniform F) :
    Run Zero (fun p : ℕ × ℕ => F.pad p.1 p.2) := by
  exact (h.base.comp Run.fst).join (Run.snd.nsub (h.size.comp Run.fst)).clique

theorem Uniform.bound (h : Uniform F) : Run jump F.bound := by
  have hh : Computes jump Halt := Run.oracle
  have hm := (Run.const 8).qmul (h.count.lift (X:=jump)).toRat
  exact hh.ite hm (hm.qsub (.const 3))

theorem radius_run : Run Zero radius := by
  exact (Run.const 1).qdiv ((Run.const 4).qmul Run.id.toRat)

theorem Aim.z_run (b : Aim) : Run Zero b.z := by
  cases b
  · exact radius_run
  · exact Run.const 0

theorem radius_nonneg (n : ℕ) : 0 ≤ radius n := by
  unfold radius
  positivity

theorem Aim.z_nonneg (b : Aim) (n : ℕ) : 0 ≤ b.z n := by
  cases b
  · exact radius_nonneg n
  · exact le_rfl

theorem Aim.slack_nonneg (b : Aim) : 0 ≤ b.slack := by
  cases b <;> norm_num [Aim.slack]

end BoundaryDomains.Effective
