import Statement.Foundations.FiniteTestCompiler.TrialNumbers

/-! # The distinct neutral and active register numbers -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

open Template
variable {d : ℕ} {p : A → Inversion}

theorem option_range (a : Option (Fin d)) : optionNumber a < d+1 := by
  cases a with
  | none => simp [optionNumber]
  | some i => exact Nat.succ_lt_succ i.isLt

theorem option_unique : Function.Injective (optionNumber (d := d)) := by
  rintro (_|i) (_|j) <;> simp [optionNumber,Fin.ext_iff]

theorem signal_unique : Function.Injective (signalNumber (d := d)) := by
  rintro (i|⟨⟩) (j|⟨⟩)
  · simp only [signalNumber,Sum.inl.injEq]
    exact fun h => option_unique h
  · exact fun h => False.elim ((option_range i).ne h)
  · exact fun h => False.elim ((option_range j).ne h.symm)
  · exact fun _ => rfl

end BoundaryDomains.Bounded
