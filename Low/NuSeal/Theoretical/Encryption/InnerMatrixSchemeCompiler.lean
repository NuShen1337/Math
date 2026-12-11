import Theoretical.Encryption.InnerMatrixSchemePayload
import Theoretical.Compiler.CompiledPublicData

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # Actual inner metadata kernel for the common evaluator's honest KeyGen

Compiler dimensions are fixed before the descriptor is sampled. Both compiler
and inner tapes are independent uniform bit vectors. Public metadata contains
(A,Ax,G,t); the fixed-weight x and integer Fwd answer remain separate secrets.
The planted point appears only in the private Fwd computation.
-/
namespace NuSeal.InnerMatrixScheme
open scoped BigOperators
open Compiler KEWitnessEncoding FiniteRealLaw

/-- Dimension transport preserving all scalar coefficients and integer targets. -/
def castStatement {p p' : Compiler.Parameters} (h : p = p')
    (ξ : Statement p.n p.coefficientCount) : Statement p'.n p'.coefficientCount := h ▸ ξ

def castAnswer {p p' : Compiler.Parameters} (h : p = p')
    (z : Fin p.coefficientCount → Int) : Fin p'.coefficientCount → Int := h ▸ z

theorem castStatement_q {p p' : Compiler.Parameters} (h : p = p')
    (ξ : Statement p.n p.coefficientCount) : (castStatement h ξ).q = ξ.q := by subst p'; rfl

theorem castStatement_radius {p p' : Compiler.Parameters} (h : p = p')
    (ξ : Statement p.n p.coefficientCount) : (castStatement h ξ).radius = ξ.radius := by
  subst p'; rfl

theorem castStatement_relation {p p' : Compiler.Parameters} (h : p = p')
    (ξ : Statement p.n p.coefficientCount) (z : Fin p.coefficientCount → Int) :
    ScalarRelation (castStatement h ξ) (castAnswer h z) ↔ ScalarRelation ξ z := by
  subst p'; rfl

namespace Generated
variable {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)

noncomputable def config : Config := Config.ofCompiler (CompiledPublicData.parameters g N)
abbrev CompilerTape := CompiledPublicData.Tape g N
abbrev Data := CompilerTape g N × KeyTape (config g N)

noncomputable def statement (code : Fin s → Bool) (tape : CompilerTape g N) :
    Statement (config g N).n (config g N).k :=
  castStatement (CompiledPublicData.parameters_eq g N code)
    (generatedStatement g code N (List.ofFn tape))

theorem statement_q (code : Fin s → Bool) (tape : CompilerTape g N) :
    (statement g N code tape).q = (config g N).q := by
  rw [statement, castStatement_q]
  change ((g.pinned code).compilerParameters N).q = (CompiledPublicData.parameters g N).q
  rw [CompiledPublicData.parameters_eq]

theorem statement_radius (code : Fin s → Bool) (tape : CompilerTape g N) :
    (statement g N code tape).radius = (config g N).radius := by
  rw [statement, castStatement_radius]
  change ((g.pinned code).compilerParameters N).radius = (CompiledPublicData.parameters g N).radius
  rw [CompiledPublicData.parameters_eq]

noncomputable def G (code : Fin s → Bool) (tape : CompilerTape g N) :
    Matrix (Fin (config g N).n) (Fin (config g N).k) (ZMod (config g N).q) :=
  fun i j => ((statement g N code tape).matrix i j : ZMod (config g N).q)

noncomputable def t (code : Fin s → Bool) (tape : CompilerTape g N) :
    Fin (config g N).n → ZMod (config g N).q :=
  fun i => ((statement g N code tape).target i : ZMod (config g N).q)

noncomputable def answer (point : Fin a → Bool) (code : Fin s → Bool)
    (tape : CompilerTape g N) : Fin (config g N).k → Int :=
  castAnswer (CompiledPublicData.parameters_eq g N code)
    (flattenAnswer (g.pinned code) N (g.ScalarFwd code N (List.ofFn tape) point))

theorem answer_relation (point : Fin a → Bool) (code : Fin s → Bool)
    (tape : CompilerTape g N) (hp : g.eval code point = true) :
    ScalarRelation (statement g N code tape) (answer g N point code tape) := by
  unfold statement answer
  rw [castStatement_relation]
  exact (compilerStatement_flatten_relation_iff (g.pinned code) N (List.ofFn tape) _).mpr
    (g.ScalarFwd_complete code N (List.ofFn tape) point hp)

theorem G_answer (point : Fin a → Bool) (code : Fin s → Bool)
    (tape : CompilerTape g N) (hp : g.eval code point = true) :
    (G g N code tape).mulVec (fun i => (answer g N point code tape i : ZMod (config g N).q)) =
      t g N code tape := by
  funext i
  have h := (answer_relation g N point code tape hp).1 i
  rw [statement_q] at h
  have hh := (ZMod.intCast_eq_intCast_iff _ _ (config g N).q).mpr h
  simpa only [G, t, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul] using hh

/-- The full independent public-generation coin kernel, before erasing x. -/
noncomputable def dataLaw (_code : Fin s → Bool) : FiniteRealLaw (Data g N) := uniform _

/-- Public metadata does not receive a planted point or Fwd witness. -/
noncomputable def publish (code : Fin s → Bool) (data : Data g N) : PublicKey (config g N) :=
  (keyGen (config g N) (G g N code data.1) (t g N code data.1) data.2).1

/-- x and z are retained only by the secret projection of the honest generator. -/
noncomputable def secret (point : Fin a → Bool) (code : Fin s → Bool) (data : Data g N) :
    SecretKey (config g N) :=
  ((keyGen (config g N) (G g N code data.1) (t g N code data.1) data.2).2,
    answer g N point code data.1)

noncomputable def fullKey (point : Fin a → Bool) (code : Fin s → Bool) (data : Data g N) :
    PublicKey (config g N) × SecretKey (config g N) :=
  (publish g N code data, secret g N point code data)

theorem every_tape_valid (point : Fin a → Bool) (code : Fin s → Bool) (data : Data g N)
    (hp : g.eval code point = true) :
    ValidKey (config g N) (publish g N code data) (secret g N point code data) :=
  keyGen_valid _ _ _ _ _ (G_answer g N point code data.1 hp)

theorem every_tape_Mv_eq_u (point : Fin a → Bool) (code : Fin s → Bool) (data : Data g N)
    (hp : g.eval code point = true) :
    (matrix (config g N) (publish g N code data)).mulVec
      (secretVector (config g N) (secret g N point code data)) =
      target (config g N) (publish g N code data) :=
  matrix_secret_eq _ _ _ (every_tape_valid g N point code data hp)

/-- This law includes every compiler tape and every A/x tape, without conditioning. -/
noncomputable def publicLaw (code : Fin s → Bool) : FiniteRealLaw (PublicKey (config g N)) :=
  (dataLaw g N code).map (publish g N code)

theorem publicLaw_all_tapes (code : Fin s → Bool) (test : PublicKey (config g N) → ℝ) :
    (publicLaw g N code).expect test =
      (uniform (Data g N)).expect (fun data => test (publish g N code data)) := by
  simp only [publicLaw, dataLaw, expect_map]

theorem point_independent_public_projection (point point' : Fin a → Bool)
    (code : Fin s → Bool) (data : Data g N) :
    (fullKey g N point code data).1 = (fullKey g N point' code data).1 := rfl

theorem dataLaw_point_independent (point point' : Fin a → Bool) (code : Fin s → Bool) :
    (fun _ : Fin a → Bool => dataLaw g N code) point =
      (fun _ : Fin a → Bool => dataLaw g N code) point' := rfl

theorem dataLaw_independent (code : Fin s → Bool) :
    dataLaw g N code = (uniform (CompilerTape g N)).joint
      (fun _ => uniform (KeyTape (config g N))) := uniform_prod

theorem config_fits : (config g N).Fits := ofCompiler_fits _

end Generated
end NuSeal.InnerMatrixScheme
