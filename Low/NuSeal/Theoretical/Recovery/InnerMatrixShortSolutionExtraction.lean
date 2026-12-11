import Theoretical.Encryption.InnerMatrixShortSolution

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # Inner short-solution projection through the actual compiler Ext

Every short integer solution of the published M yields a short answer for the
unchanged generated G and t. The explicit inverse dimension transport and the
actual scalar Ext then produce an accepting evaluator input, on every public
compiler tape. This says nothing about recovering matching outer OT tapes.
-/
namespace NuSeal.InnerMatrixScheme
open scoped BigOperators
open Compiler KEWitnessEncoding

/-- Inverse dimension transport of an arbitrary answer, not just an honest Fwd answer. -/
theorem castStatement_relation_iff {p p' : Compiler.Parameters} (h : p = p')
    (ξ : Statement p.n p.coefficientCount) (z : Fin p'.coefficientCount → Int) :
    ScalarRelation (castStatement h ξ) z ↔ ScalarRelation ξ (castAnswer h.symm z) := by
  subst p'
  rfl

namespace Generated
variable {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)

/-- The arbitrary solution's second block, transported back to the actual compiler layout. -/
noncomputable def shortSolutionAnswer (code : Fin s → Bool)
    (v : Column (config g N) → Int) :
    Fin ((g.pinned code).compilerParameters N).coefficientCount → Int :=
  castAnswer (CompiledPublicData.parameters_eq g N code).symm (fun j => v (.inr j))

/-- The literal z projection satisfies the public compiled scalar relation. -/
theorem every_short_solution_relation (code : Fin s → Bool) (data : Data g N)
    (v : Column (config g N) → Int)
    (hv : (matrix (config g N) (publish g N code data)).mulVec
      (fun i => (v i : ZMod (config g N).q)) = target (config g N) (publish g N code data))
    (hnorm : integerNormSq (config g N) v ≤ ((config g N).K0 : Int)) :
    ScalarRelation (statement g N code data.1) (fun j => v (.inr j)) := by
  have hout := every_short_solution (CompiledPublicData.parameters g N)
    (publish g N code data) v hv hnorm
  constructor
  · intro i
    rw [statement_q]
    apply (ZMod.intCast_eq_intCast_iff _ _ (config g N).q).mp
    have h := congrFun hout.2.2.2 i
    change (G g N code data.1).mulVec (fun j => (v (.inr j) : ZMod (config g N).q)) i =
      t g N code data.1 i at h
    simpa only [G, t, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul] using h
  · rw [statement_radius]
    exact hout.2.2.1

/-- All compiler equations and its exact integer norm budget follow from M alone. -/
theorem every_short_solution_compiler_relation (code : Fin s → Bool) (data : Data g N)
    (v : Column (config g N) → Int)
    (hv : (matrix (config g N) (publish g N code data)).mulVec
      (fun i => (v i : ZMod (config g N).q)) = target (config g N) (publish g N code data))
    (hnorm : integerNormSq (config g N) v ≤ ((config g N).K0 : Int)) :
    (g.pinned code).RawScalarComp N (List.ofFn data.1)
      (unflattenAnswer (g.pinned code) N (shortSolutionAnswer g N code v)) := by
  have hr := every_short_solution_relation g N code data v hv hnorm
  rw [statement, castStatement_relation_iff] at hr
  exact (compilerStatement_relation_iff (g.pinned code) N (List.ofFn data.1) _).mp hr

/-- The actual scalar Ext applied to the projected and unflattened integer answer. -/
noncomputable def extractShortSolution (code : Fin s → Bool) (data : Data g N)
    (v : Column (config g N) → Int) : Fin a → Bool :=
  g.ScalarExt code N (List.ofFn data.1)
    (unflattenAnswer (g.pinned code) N (shortSolutionAnswer g N code v))

/-- Every short solution of the genuine published M extracts an accepting source input.
The theorem is point-free and holds for every compiler tape and inner key tape. -/
theorem every_short_solution_Ext (code : Fin s → Bool) (data : Data g N)
    (v : Column (config g N) → Int)
    (hv : (matrix (config g N) (publish g N code data)).mulVec
      (fun i => (v i : ZMod (config g N).q)) = target (config g N) (publish g N code data))
    (hnorm : integerNormSq (config g N) v ≤ ((config g N).K0 : Int)) :
    g.eval code (extractShortSolution g N code data v) = true :=
  g.scalar_every_answer_Ext code N (List.ofFn data.1) _
    (every_short_solution_compiler_relation g N code data v hv hnorm)

end Generated
end NuSeal.InnerMatrixScheme

#print axioms NuSeal.InnerMatrixScheme.Generated.every_short_solution_relation
#print axioms NuSeal.InnerMatrixScheme.Generated.every_short_solution_compiler_relation
#print axioms NuSeal.InnerMatrixScheme.Generated.every_short_solution_Ext
