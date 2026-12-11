import Theoretical.Transfer.Classical.EncodedClassicalOriginalMenu

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Complete physical classical resource closure for every entry of the fixed
actual-role menu. Source bounds charge the actual NAND primitives, including
all their tape and serialized code. -/
noncomputable section
namespace NuSeal.EncodedClassicalOriginalMenu
open EncodedOracleDAG WrapperResources
open EncodedOTSupportMenu hiding Implementation compile compiledAcceptance compiledGap compile_law
open scoped BigOperators

theorem compile_polynomialFamily (C d D Ag kg jg Ap kp jp : Nat)
    {count keyWidth : Nat → Nat}
    (inputWidth answerWidth : ∀ lam, Fin (count lam) → Nat)
    (size : ∀ lam, Fin (count lam) → Nat)
    (impl : ∀ lam, Implementation (inputWidth lam) (answerWidth lam))
    (reduce : ∀ lam i, NandArithmetic.Circuit (keyWidth lam) (inputWidth lam i))
    (hcount : ∀ lam, count lam ≤ (actualRoleSourceMenu C d D lam).card)
    (hsize : ∀ lam i, size lam i ∈ actualRoleSourceMenu C d D lam)
    (hkey : PolynomiallyBounded keyWidth)
    (hreduce : ∀ lam i, (reduce lam i).gates ≤
      Ag * (size lam i + 1)^kg * (lam + 1)^jg)
    (hprimitive : ∀ lam i, (impl lam i).measuredResource ≤
      Ap * (size lam i + 1)^kp * (lam + 1)^jp) :
    ClassicalOracleBackend.PolynomialFamily (fun lam =>
      compile (inputWidth lam) (answerWidth lam) (impl lam) (reduce lam)) := by
  have hc := menu_count_polynomiallyBounded C d D count hcount
  have hgs := menu_fin_sum_polynomiallyBounded C d D Ag kg jg count size
    (fun lam i => (reduce lam i).gates) hcount hsize hreduce
  have hps := menu_fin_sum_polynomiallyBounded C d D Ap kp jp count size
    (fun lam i => (impl lam i).measuredResource) hcount hsize hprimitive
  apply EncodedClassicalOriginalBackendFamilies.compiled_polynomialFamily impl
    (fun lam => receiver (inputWidth lam) (answerWidth lam) (reduce lam))
    hkey (polynomiallyBounded_const 1)
  · simpa only [receiver_constants] using
      polynomiallyBounded_add hc (polynomiallyBounded_const 1)
  · simpa only [receiver_gates] using
      polynomiallyBounded_add hgs
        (polynomiallyBounded_mul (polynomiallyBounded_const 3) hc)
  · simpa only [receiver_oracleCost] using hps

theorem actual_compile_polynomialFamily (C d D Ag kg jg Ap kp jp : Nat)
    {keyWidth : Nat → Nat}
    (inputWidth answerWidth : ∀ lam, Fin (actualCount C d D lam) → Nat)
    (impl : ∀ lam, Implementation (inputWidth lam) (answerWidth lam))
    (reduce : ∀ lam i, NandArithmetic.Circuit (keyWidth lam) (inputWidth lam i))
    (hkey : PolynomiallyBounded keyWidth)
    (hreduce : ∀ lam i, (reduce lam i).gates ≤
      Ag * (actualSize C d D lam i + 1)^kg * (lam + 1)^jg)
    (hprimitive : ∀ lam i, (impl lam i).measuredResource ≤
      Ap * (actualSize C d D lam i + 1)^kp * (lam + 1)^jp) :
    ClassicalOracleBackend.PolynomialFamily (fun lam =>
      compile (inputWidth lam) (answerWidth lam) (impl lam) (reduce lam)) := by
  exact compile_polynomialFamily C d D Ag kg jg Ap kp jp inputWidth answerWidth
    (actualSize C d D) impl reduce (fun lam => by simp) (actualSize_mem C d D)
    hkey hreduce hprimitive

/-- One source resource monomial is fixed before every native parameter and
all menu entries. No whole-menu efficiency premise is needed. -/
theorem actual_source_compile_polynomialFamily (C d D Ag kg jg : Nat) (hC : 16 ≤ C)
    {keyWidth : Nat → Nat}
    (source : ∀ M (hM : 16 ≤ M),
      ClassicalOracleBackend.Primitive (matrixWidth M) (answerWidth M hM + 1))
    (reduce : ∀ lam i, NandArithmetic.Circuit (keyWidth lam) (actualInputWidth C d D lam i))
    (hkey : PolynomiallyBounded keyWidth)
    (hreduce : ∀ lam i, (reduce lam i).gates ≤
      Ag * (actualSize C d D lam i + 1)^kg * (lam + 1)^jg)
    (hsource : ∃ bound : Monomial, ∀ M (hM : 16 ≤ M),
      (source M hM).measuredResource ≤ bound.eval M) :
    ClassicalOracleBackend.PolynomialFamily (fun lam =>
      compile (actualInputWidth C d D lam) (actualAnswerWidth C d D lam hC)
        (fun i => source _ (actualSize_ge_sixteen C d D lam hC i)) (reduce lam)) := by
  obtain ⟨bound, hbound⟩ := hsource
  apply actual_compile_polynomialFamily C d D Ag kg jg bound.coefficient bound.degree 0
    (actualInputWidth C d D) (fun lam => actualAnswerWidth C d D lam hC)
    (fun lam i => source _ (actualSize_ge_sixteen C d D lam hC i)) reduce hkey hreduce
  intro lam i
  simpa only [pow_zero, Nat.mul_one, Monomial.eval] using
    hbound _ (actualSize_ge_sixteen C d D lam hC i)

end NuSeal.EncodedClassicalOriginalMenu

#print axioms NuSeal.EncodedClassicalOriginalMenu.compile_polynomialFamily
#print axioms NuSeal.EncodedClassicalOriginalMenu.actual_compile_polynomialFamily
#print axioms NuSeal.EncodedClassicalOriginalMenu.actual_source_compile_polynomialFamily
