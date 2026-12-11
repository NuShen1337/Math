import Theoretical.Transfer.SparseRoleCoverage
import Theoretical.Transfer.Quantum.QuantumOracleBackendFlatBudget
import Theoretical.Primitives.EncodedOTSupportMenu

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# Measured resources of the complete actual-role support menu

The coefficients and degrees below are fixed before the primitive index. Every
entry of the actual dyadic menu is charged, including its actual primitive code
and serialized advice. No source size is selected using the unknown good set.
-/
namespace NuSeal.EncodedOTSupportMenu
open WrapperResources QuantumOracleBackend
open scoped BigOperators

/-- The complete menu cardinality, including every nongood source index. -/
def actualCount (C d D lam : Nat) : Nat :=
  Fintype.card (OTSupportReduction.ActualMenu C d D lam)

/-- A fixed finite ordering of the full menu. No good-index set is an input. -/
noncomputable def actualEntry (C d D lam : Nat) :
    Fin (actualCount C d D lam) ≃ OTSupportReduction.ActualMenu C d D lam :=
  (Fintype.equivFin (OTSupportReduction.ActualMenu C d D lam)).symm

noncomputable def actualSize (C d D lam : Nat) (i : Fin (actualCount C d D lam)) : Nat :=
  (actualEntry C d D lam i).val

@[simp] theorem actualCount_eq_card (C d D lam : Nat) :
    actualCount C d D lam = (actualRoleSourceMenu C d D lam).card := by
  simp [actualCount, OTSupportReduction.ActualMenu]

theorem actualSize_mem (C d D lam : Nat) (i : Fin (actualCount C d D lam)) :
    actualSize C d D lam i ∈ actualRoleSourceMenu C d D lam :=
  (actualEntry C d D lam i).property

theorem actualSize_injective (C d D lam : Nat) :
    Function.Injective (actualSize C d D lam) := by
  intro i j h
  apply (actualEntry C d D lam).injective
  exact Subtype.ext h

/-- Every actual menu source has a position in the compiled finite bundle. -/
theorem actualSize_surjective (C d D lam M : Nat)
    (hM : M ∈ actualRoleSourceMenu C d D lam) :
    ∃ i, actualSize C d D lam i = M := by
  refine ⟨(actualEntry C d D lam).symm ⟨M, hM⟩, ?_⟩
  simp [actualSize]

theorem actualSize_ge_sixteen (C d D lam : Nat) (hC : 16 ≤ C)
    (i : Fin (actualCount C d D lam)) : 16 ≤ actualSize C d D lam i :=
  OTSupportReduction.actualMenu_ge_sixteen C d D lam hC (actualEntry C d D lam i)

/-- The existing actual-role sum estimate, packaged as one fixed monomial. -/
def menuSumEnvelope (d D A k j : Nat) : Monomial :=
  ⟨(actualRoleMenuExponent d D + 1) * A * 2 ^ k,
    actualRoleMenuExponent d D * k + j + 1⟩

theorem menu_sum_le (C d D lam A k j : Nat) (cost : Nat → Nat)
    (hcost : ∀ M ∈ actualRoleSourceMenu C d D lam,
      cost M ≤ A * (M + 1) ^ k * (lam + 1) ^ j) :
    (∑ M ∈ actualRoleSourceMenu C d D lam, cost M) ≤
      (menuSumEnvelope d D A k j).eval lam := by
  exact (Finset.sum_le_sum hcost).trans
    (actualRoleSourceMenu_sum_polynomial_cost C d D lam A k j)

theorem menu_sum_polynomiallyBounded (C d D A k j : Nat)
    (cost : Nat → Nat → Nat)
    (hcost : ∀ lam M, M ∈ actualRoleSourceMenu C d D lam →
      cost lam M ≤ A * (M + 1) ^ k * (lam + 1) ^ j) :
    PolynomiallyBounded (fun lam =>
      ∑ M ∈ actualRoleSourceMenu C d D lam, cost lam M) :=
  ⟨menuSumEnvelope d D A k j,
    fun lam => menu_sum_le C d D lam A k j (cost lam) (hcost lam)⟩

/-- The same bound applies to the actual finite enumeration, without requiring
the resources to forget the enumeration coordinate. -/
theorem menu_fin_sum_le (C d D lam A k j count : Nat)
    (size : Fin count → Nat) (cost : Fin count → Nat)
    (hcount : count ≤ (actualRoleSourceMenu C d D lam).card)
    (hsize : ∀ i, size i ∈ actualRoleSourceMenu C d D lam)
    (hcost : ∀ i, cost i ≤ A * (size i + 1) ^ k * (lam + 1) ^ j) :
    (∑ i, cost i) ≤ (menuSumEnvelope d D A k j).eval lam := by
  let B := A * 2 ^ k * (lam + 1) ^ (actualRoleMenuExponent d D * k + j)
  have hsum : (∑ i, cost i) ≤ count * B := by
    calc
      _ ≤ ∑ _i : Fin count, B := Finset.sum_le_sum (fun i _ =>
        (hcost i).trans
          (actualRoleSourceMenu_entry_polynomial_cost C d D lam (size i) A k j (hsize i)))
      _ = _ := by simp
  have hcard := hcount.trans (actualRoleSourceMenu_card_le_linear C d D lam)
  apply hsum.trans
  have h := Nat.mul_le_mul_right B hcard
  simpa only [menuSumEnvelope, Monomial.eval, B, pow_succ,
    mul_assoc, mul_left_comm, mul_comm] using h

theorem menu_fin_sum_polynomiallyBounded (C d D A k j : Nat)
    (count : Nat → Nat) (size : ∀ lam, Fin (count lam) → Nat)
    (cost : ∀ lam, Fin (count lam) → Nat)
    (hcount : ∀ lam, count lam ≤ (actualRoleSourceMenu C d D lam).card)
    (hsize : ∀ lam i, size lam i ∈ actualRoleSourceMenu C d D lam)
    (hcost : ∀ lam i,
      cost lam i ≤ A * (size lam i + 1) ^ k * (lam + 1) ^ j) :
    PolynomiallyBounded (fun lam => ∑ i, cost lam i) :=
  ⟨menuSumEnvelope d D A k j, fun lam =>
    menu_fin_sum_le C d D lam A k j (count lam) (size lam) (cost lam)
      (hcount lam) (hsize lam) (hcost lam)⟩

theorem menu_count_polynomiallyBounded (C d D : Nat) (count : Nat → Nat)
    (hcount : ∀ lam, count lam ≤ (actualRoleSourceMenu C d D lam).card) :
    PolynomiallyBounded count := by
  refine ⟨⟨actualRoleMenuExponent d D + 1, 1⟩, fun lam => ?_⟩
  simpa only [Monomial.eval, pow_one] using
    (hcount lam).trans (actualRoleSourceMenu_card_le_linear C d D lam)

/-- The concrete reduction gates and primitive resources provide every
nonconstant source budget. The three NAND gates per coordinate are the
ordinary OR fold; its false seed contributes one constant. -/
theorem flatCompiled_polynomialFamily_of_menu_costs
    (C d D Ag kg jg Ap kp jp : Nat)
    {sig : Nat → EncodedOracleDAG.Signature} {inputs count : Nat → Nat}
    (impl : ∀ lam, QuantumOracleBackend.Implementation (sig lam))
    (circuit : ∀ lam, EncodedOracleDAG.Circuit (sig lam) (inputs lam) 1)
    (size : ∀ lam, Fin (count lam) → Nat)
    (reductionGates primitiveResources : ∀ lam, Fin (count lam) → Nat)
    (hcount : ∀ lam, count lam ≤ (actualRoleSourceMenu C d D lam).card)
    (hsize : ∀ lam i, size lam i ∈ actualRoleSourceMenu C d D lam)
    (hi : PolynomiallyBounded inputs)
    (hg : ∀ lam i, reductionGates lam i ≤
      Ag * (size lam i + 1) ^ kg * (lam + 1) ^ jg)
    (hp : ∀ lam i, primitiveResources lam i ≤
      Ap * (size lam i + 1) ^ kp * (lam + 1) ^ jp)
    (hconstants : ∀ lam, (circuit lam).program.constants ≤ count lam + 1)
    (hgates : ∀ lam, (circuit lam).program.gates ≤
      (∑ i, reductionGates lam i) + 3 * count lam)
    (hcalls : ∀ lam, (circuit lam).program.calls ≤ count lam)
    (horacle : ∀ lam, (circuit lam).program.oracleCost
      (fun op => (impl lam op).measuredResource) ≤ ∑ i, primitiveResources lam i) :
    PolynomialFamily (fun lam => flatCompile (impl lam) (circuit lam)) := by
  have hc := menu_count_polynomiallyBounded C d D count hcount
  have hgs := menu_fin_sum_polynomiallyBounded C d D Ag kg jg count size
    reductionGates hcount hsize hg
  have hps := menu_fin_sum_polynomiallyBounded C d D Ap kp jp count size
    primitiveResources hcount hsize hp
  apply flatCompiled_polynomialFamily impl circuit hi (polynomiallyBounded_const 1)
  · exact polynomiallyBounded_of_le
      (polynomiallyBounded_add hc (polynomiallyBounded_const 1)) hconstants
  · exact polynomiallyBounded_of_le
      (polynomiallyBounded_add hgs
        (polynomiallyBounded_mul (polynomiallyBounded_const 3) hc)) hgates
  · exact polynomiallyBounded_of_le hc hcalls
  · exact polynomiallyBounded_of_le hps horacle

/-- A pointwise, fully measured bound for this exact compiled receiver. The
primitive total includes all literal code and advice at every menu position. -/
theorem compile_measuredResource_le {count keyWidth : Nat}
    (inputWidth answerWidth : Fin count → Nat)
    (impl : Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) :
    (compile inputWidth answerWidth impl reduce).measuredResource ≤
      flatCompileBudget (2 * keyWidth + 1 + 2 * (count + 1) +
        2 * ((∑ i, (reduce i).gates) + 3 * count) + count +
        2 * ∑ i, (impl i).measuredResource) := by
  apply flatCompile_measuredResource_le_of_sum_le impl
    (receiver inputWidth answerWidth reduce)
  have hw := source_wires_le impl (receiver inputWidth answerWidth reduce).program
  simp only [receiver_constants, receiver_gates, receiver_oracleCost] at hw
  simp only [flatSteps, receiver_constants, receiver_gates, receiver_calls,
    receiver_oracleCost]
  simp only [signature] at hw ⊢
  omega

/-- The actual all-entry receiver family is polynomial from polynomial input
width and fixed bivariate bounds on the actual external reduction NAND graphs
and actual primitive programs. No polynomial whole-wrapper premise occurs. -/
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
      Ag * (size lam i + 1) ^ kg * (lam + 1) ^ jg)
    (hprimitive : ∀ lam i, (impl lam i).measuredResource ≤
      Ap * (size lam i + 1) ^ kp * (lam + 1) ^ jp) :
    PolynomialFamily (fun lam =>
      compile (inputWidth lam) (answerWidth lam) (impl lam) (reduce lam)) := by
  apply flatCompiled_polynomialFamily_of_menu_costs C d D Ag kg jg Ap kp jp impl
    (fun lam => receiver (inputWidth lam) (answerWidth lam) (reduce lam)) size
    (fun lam i => (reduce lam i).gates) (fun lam i => (impl lam i).measuredResource)
    hcount hsize hkey hreduce hprimitive <;> intro lam <;> simp

/-- The already proved finite-code law inherits admission from those local
costs. The menu law itself is derived, not an input admission hypothesis. -/
theorem compile_nonuniformPolynomialLaw (C d D Ag kg jg Ap kp jp : Nat)
    {count keyWidth : Nat → Nat}
    (inputWidth answerWidth : ∀ lam, Fin (count lam) → Nat)
    (size : ∀ lam, Fin (count lam) → Nat)
    (impl : ∀ lam, Implementation (inputWidth lam) (answerWidth lam))
    (reduce : ∀ lam i, NandArithmetic.Circuit (keyWidth lam) (inputWidth lam i))
    (hcount : ∀ lam, count lam ≤ (actualRoleSourceMenu C d D lam).card)
    (hsize : ∀ lam i, size lam i ∈ actualRoleSourceMenu C d D lam)
    (hkey : PolynomiallyBounded keyWidth)
    (hreduce : ∀ lam i, (reduce lam i).gates ≤
      Ag * (size lam i + 1) ^ kg * (lam + 1) ^ jg)
    (hprimitive : ∀ lam i, (impl lam i).measuredResource ≤
      Ap * (size lam i + 1) ^ kp * (lam + 1) ^ jp) :
    NonuniformPolynomialLaw (fun lam key =>
      (freshRun (inputWidth lam) (answerWidth lam) (impl lam) (reduce lam) key).map
        (fun bits (_ : Fin 1) => OTSupportReduction.menuOr bits)) := by
  refine ⟨fun lam => compile (inputWidth lam) (answerWidth lam) (impl lam) (reduce lam),
    compile_polynomialFamily C d D Ag kg jg Ap kp jp inputWidth answerWidth size impl
      reduce hcount hsize hkey hreduce hprimitive, ?_⟩
  intro lam key
  exact compile_law (inputWidth lam) (answerWidth lam) (impl lam) (reduce lam) key

/-- Specialization to the entire actual-role menu discharges its cardinality
and membership premises from the fixed complete enumeration above. -/
theorem actual_compile_polynomialFamily (C d D Ag kg jg Ap kp jp : Nat)
    {keyWidth : Nat → Nat}
    (inputWidth answerWidth : ∀ lam, Fin (actualCount C d D lam) → Nat)
    (impl : ∀ lam, Implementation (inputWidth lam) (answerWidth lam))
    (reduce : ∀ lam i, NandArithmetic.Circuit (keyWidth lam) (inputWidth lam i))
    (hkey : PolynomiallyBounded keyWidth)
    (hreduce : ∀ lam i, (reduce lam i).gates ≤
      Ag * (actualSize C d D lam i + 1) ^ kg * (lam + 1) ^ jg)
    (hprimitive : ∀ lam i, (impl lam i).measuredResource ≤
      Ap * (actualSize C d D lam i + 1) ^ kp * (lam + 1) ^ jp) :
    PolynomialFamily (fun lam =>
      compile (inputWidth lam) (answerWidth lam) (impl lam) (reduce lam)) := by
  exact compile_polynomialFamily C d D Ag kg jg Ap kp jp inputWidth answerWidth
    (actualSize C d D) impl reduce (fun lam => by simp) (actualSize_mem C d D)
    hkey hreduce hprimitive

end NuSeal.EncodedOTSupportMenu

#print axioms NuSeal.EncodedOTSupportMenu.menu_sum_le
#print axioms NuSeal.EncodedOTSupportMenu.actualCount_eq_card
#print axioms NuSeal.EncodedOTSupportMenu.actualSize_mem
#print axioms NuSeal.EncodedOTSupportMenu.actualSize_injective
#print axioms NuSeal.EncodedOTSupportMenu.actualSize_surjective
#print axioms NuSeal.EncodedOTSupportMenu.menu_fin_sum_le
#print axioms NuSeal.EncodedOTSupportMenu.menu_fin_sum_polynomiallyBounded
#print axioms NuSeal.EncodedOTSupportMenu.flatCompiled_polynomialFamily_of_menu_costs
#print axioms NuSeal.EncodedOTSupportMenu.compile_measuredResource_le
#print axioms NuSeal.EncodedOTSupportMenu.compile_polynomialFamily
#print axioms NuSeal.EncodedOTSupportMenu.compile_nonuniformPolynomialLaw
#print axioms NuSeal.EncodedOTSupportMenu.actual_compile_polynomialFamily
