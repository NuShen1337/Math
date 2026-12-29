import Theoretical.Foundations.Oracle.LimitFind
import Theoretical.Foundations.Oracle.LimitStep
import Theoretical.Foundations.Oracle.Halting

/-! # Limit computation below the halting set -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem jump_stages : Stages (fun i => Part.some (jump i)) := by
  have hs : Computes Zero (fun z : ℕ × ℕ => seen z.1 z.2) := sees Run.fst Run.snd
  refine ⟨_, hs.flag_run,fun i y hy => ?_⟩
  obtain rfl := Part.mem_some_iff.mp hy
  by_cases h : Halt i
  · obtain ⟨t,ht⟩ := halt_seen h
    exact ⟨t,fun s hs' => by simp [jump,flag,h,seen_mono ht hs']⟩
  · exact ⟨0,fun s _ => by simp [jump,flag,h,show ¬seen i s from h ∘ seen_halt]⟩

theorem recursive_stages {u : ℕ → Part ℕ}
    (hu : Nat.RecursiveIn {fun i => Part.some (jump i)} u) : Stages u := by
  induction hu with
  | zero => exact Stages.total (Run.const 0)
  | succ => exact Stages.total (Run.id.succ)
  | left => exact Stages.total Run.id.unpair.left
  | right => exact Stages.total Run.id.unpair.right
  | oracle g hg =>
    rw [Set.mem_singleton_iff.mp hg]
    exact jump_stages
  | pair _ _ a b => exact a.pair b
  | comp _ _ a b => exact a.comp b
  | prec _ _ a b => exact a.recursion b
  | rfind _ a => exact a.find

theorem Run.stages {u : A → ℕ} (hu : Run jump u)
    (he : Computes Zero (fun z : A × A => z.1 = z.2)) :
    ∃ v : A × ℕ → ℕ, Run Zero v ∧
      ∀ a, ∃ t, ∀ s ≥ t, v (a,s) = u a := by
  obtain ⟨w,hw,ew⟩ := hu
  obtain ⟨c,hc,ec⟩ := he.number
  obtain ⟨f,hf,ef⟩ := recursive_stages hw
  refine ⟨_,hf.comp ((hc.comp Run.fst).pair Run.snd),fun a => ?_⟩
  have h : w (c a) = u a := (ew _).trans (congrArg u (ec _))
  exact ef _ _ (Part.mem_some_iff.mpr h.symm)

end BoundaryDomains.Effective
