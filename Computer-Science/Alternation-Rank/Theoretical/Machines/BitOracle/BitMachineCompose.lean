import Theoretical.Machines.BitOracle.BitMachineComposeBridge
import Theoretical.Machines.Core.StackRunSize
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace NPOracle.BitMachineCompose

open Turing StateTransition

variable {A B : FinTM2} {out : A.Γ A.k₁ ≃ Bool} {inp : B.Γ B.k₀ ≃ Bool}

theorem first_start (data : List (A.Γ A.k₀)) :
    StackPhaseLink.image (firstPhase A B) (fun _ => []) (initList A data) = initList (machine A B out inp) data := by
  refine congrArg (TM2.Cfg.mk (some (.first A.main : Label A.Λ B.Λ)) (.inl A.initialState : Register A B)) ?_
  apply StackPhaseLink.place_agrees _ (fun _ _ h => Sum.inl.inj h)
  · intro k
    by_cases h : k = A.k₀
    · subst k
      exact (init_at (machine A B out inp) data).trans (init_at A data).symm
    · have other : (Sum.inl k : Slot A B) ≠ .inl A.k₀ := fun e => h (Sum.inl.inj e)
      exact (init_else (machine A B out inp) data other).trans (init_else A data h).symm
  · intro k h
    rcases k with (a | b)
    · exact False.elim (h ⟨a, rfl⟩)
    · exact init_else (machine A B out inp) data Sum.inr_ne_inl

theorem bridge_start (src : List (A.Γ A.k₁)) :
    (machine A B out inp).step (StackPhaseLink.image (firstPhase A B) (fun _ => []) (haltList A src)) =
      some (bridge A B .save src [] []) := by
  have tapes_eq : StackPhaseLink.place (firstPhase A B) (fun _ => []) (haltList A src).stk = tapes A B src [] [] := by
    apply StackPhaseLink.place_agrees _ (fun _ _ h => Sum.inl.inj h)
    · intro k; rfl
    · intro k other
      rcases k with (a | (_ | b))
      · exact False.elim (other ⟨a, rfl⟩)
      · rfl
      · exact init_empty B b
  change some (TM2.stepAux (jump .save) (.inl A.initialState)
    (StackPhaseLink.place (firstPhase A B) (fun _ => []) (haltList A src).stk)) = _
  rw [tapes_eq]
  rfl

private theorem second_finish (word : List (B.Γ B.k₁)) :
    (machine A B out inp).step (StackPhaseLink.image (secondPhase A B) (fun _ => []) (haltList B word)) =
      some (haltList (machine A B out inp) word) := by
  refine congrArg (fun t => some (TM2.Cfg.mk (none : Option (Label A.Λ B.Λ)) (.inl A.initialState : Register A B) t)) ?_
  apply StackPhaseLink.place_agrees _ (fun _ _ h => Option.some.inj (Sum.inr.inj h))
  · intro k
    by_cases h : k = B.k₁
    · subst k
      exact (halt_at (machine A B out inp) word).trans (halt_at B word).symm
    · have other : (Sum.inr (some k) : Slot A B) ≠ .inr (some B.k₁) := fun e => h (Option.some.inj (Sum.inr.inj e))
      exact (halt_else (machine A B out inp) word other).trans (halt_else B word h).symm
  · intro k h
    rcases k with (a | (_ | b))
    · exact halt_else (machine A B out inp) word Sum.inl_ne_inr
    · exact halt_else (machine A B out inp) word (fun e => Option.some_ne_none _ (Sum.inr.inj e).symm)
    · exact False.elim (h ⟨b, rfl⟩)

/-- On standard configurations a pair of finite machines executes in order
with a linear bridge through raw bits. -/
noncomputable def run_compose (data : List (A.Γ A.k₀)) (mid : List Bool) (final : List (B.Γ B.k₁)) (p q : Nat)
    (first : TM2OutputsInTime A data (some (mid.map out.symm)) p)
    (second : TM2OutputsInTime B (mid.map inp.symm) (some final) q) :
    TM2OutputsInTime (machine A B out inp) data (some final) (p + q + 2 * mid.length + 4) := by
  have a := StackPhaseLink.embed_run (firstPhase A B) (fun _ _ h => Sum.inl.inj h) (fun _ => rfl)
    (fun _ => []) A.m (instructions A B out inp) (fun _ => rfl) ⟨first⟩
  rw [first_start (out := out) (inp := inp)] at a
  have b := StackPhaseLink.embed_run (secondPhase A B) (fun _ _ h => Option.some.inj (Sum.inr.inj h)) (fun _ => rfl)
    (fun _ => []) B.m (instructions A B out inp) (fun _ => rfl) ⟨second⟩
  have run := follow (follow (follow (follow a (one (bridge_start (out := out) (inp := inp) _)))
    (run_bridge (out := out) (inp := inp) mid)) b) (one (second_finish (out := out) (inp := inp) final))
  have h : p + 1 + 2 * (mid.length + 1) + q + 1 = p + q + 2 * mid.length + 4 := by omega
  rw [h] at run
  exact Classical.choice run

open Polynomial in
private theorem polynomial_monotone (p : Polynomial Nat) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro x y h
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add (hp h) (hq h)
  | monomial degree coefficient =>
    intro x y h
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

theorem output_length {f : List Bool → List Bool} (A : TM2ComputableInPolyTime id id f) (data : List Bool) :
    (f data).length ≤ (sizeBound A).eval data.length := by
  let input := data.map A.inputAlphabet.symm
  let output := (f data).map A.outputAlphabet.symm
  let M := A.tm
  have run : EvalsToInTime M.step (initList M input) (some (haltList M output)) (A.time.eval data.length) := A.outputsFun data
  have bound := StackRunSize.length_after_run M ⟨run⟩ M.k₁
  rw [halt_at] at bound
  have initial : ((initList M input).stk M.k₁).length ≤ data.length := by
    by_cases same : M.k₁ = M.k₀
    · rw [same, init_at]; simp [input]
    · rw [init_else _ _ same]; exact Nat.zero_le _
  have total := bound.trans (Nat.add_le_add_right initial _)
  simpa only [output, M, List.length_map, sizeBound, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] using total

open Polynomial in
/-- Composition of actual bit-string polynomial-time transducers includes
the cost of transmitting the intermediate output and bounding its length. -/
noncomputable def polynomialComposition {f g : List Bool → List Bool}
    (A : TM2ComputableInPolyTime id id f) (B : TM2ComputableInPolyTime id id g) :
    TM2ComputableInPolyTime id id (fun input => g (f input)) where
  tm := machine A.tm B.tm A.outputAlphabet B.inputAlphabet
  inputAlphabet := A.inputAlphabet
  outputAlphabet := B.outputAlphabet
  time := A.time + B.time.comp (sizeBound A) + C 2 * sizeBound A + C 4
  outputsFun data := by
    have length := output_length A data
    have setup := run_compose (out := A.outputAlphabet) (inp := B.inputAlphabet)
      (data.map A.inputAlphabet.symm) (f data) ((g (f data)).map B.outputAlphabet.symm)
      (A.time.eval data.length) (B.time.eval (f data).length) (A.outputsFun data) (B.outputsFun (f data))
    refine ⟨setup.toEvalsTo, setup.steps_le_m.trans ?_⟩
    simp only [id_eq, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left (polynomial_monotone B.time length) _)
      (Nat.mul_le_mul_left 2 length)) _

end NPOracle.BitMachineCompose
