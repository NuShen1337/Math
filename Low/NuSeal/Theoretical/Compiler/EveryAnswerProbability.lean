import Theoretical.Compiler.EveryAnswerInterface

/-! # Checked extraction preserves the exact success probability

The output may be an arbitrary integer vector; the probability space is only
the adversary's finite sample space. Malformed/illegal outputs are rejected by
the supplied public decision procedure, so no event oracle is added.
-/
namespace NuSeal.EveryAnswer.ExactCompiler
open FiniteRealLaw
variable {A B : Type*} {R : A → Prop} {S : B → Prop}

def checkedExtract (e : ExactCompiler R S) [DecidablePred S] (z : B) : Option A :=
  if S z then some (e.extract z) else none

theorem checkedExtract_some_iff (e : ExactCompiler R S) [DecidablePred S]
    (z : B) (x : A) : e.checkedExtract z = some x ↔ S z ∧ e.extract z = x := by
  by_cases hz : S z <;> simp [checkedExtract, hz]

theorem checkedExtract_sound (e : ExactCompiler R S) [DecidablePred S]
    {z : B} {x : A} (h : e.checkedExtract z = some x) : R x := by
  obtain ⟨hz, hx⟩ := (e.checkedExtract_some_iff z x).mp h
  exact hx ▸ e.sound z hz

theorem checked_success_probability {Omega : Type*} [Fintype Omega]
    (e : ExactCompiler R S) [DecidablePred S]
    (mu : FiniteRealLaw Omega) (output : Omega → B) :
    mu.prob (fun w => (e.checkedExtract (output w)).isSome = true) =
      mu.prob (fun w => S (output w)) := by
  unfold FiniteRealLaw.prob
  apply FiniteRealLaw.expect_congr
  intro w
  by_cases h : S (output w) <;>
    simp [checkedExtract, h, FiniteRealLaw.indicator]

end NuSeal.EveryAnswer.ExactCompiler
