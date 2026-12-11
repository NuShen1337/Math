import Theoretical.Recovery.EncodedExtractionController
import Theoretical.Transfer.Encoded.EncodedCommonOracleEmbedding
import Theoretical.Circuits.EncodedOracleDAGPrimitives

/-! A disjoint actual H call precedes every query and occurs exactly once on
every execution path. Only its classical description is retained. -/
namespace NuSeal.EncodedExtractionController
open EncodedOracleDAG FiniteRealLaw KernelExecutionCore

def hSignature (publicWidth descriptionWidth : Nat) : Signature where
  Op := Unit
  finite := inferInstance
  inputArity _ := publicWidth
  outputArity _ := descriptionWidth

def hCall (σ : Signature) (publicWidth descriptionWidth : Nat) :
    Circuit (sumSignature σ (hSignature publicWidth descriptionWidth)) publicWidth descriptionWidth :=
  Circuit.oracle (σ := sumSignature σ (hSignature publicWidth descriptionWidth)) (Sum.inr ())

def hPrice {σ : Signature} {publicWidth descriptionWidth : Nat} :
    (sumSignature σ (hSignature publicWidth descriptionWidth)).Op → Nat :=
  Sum.elim (fun _ => 0) (fun _ => 1)

theorem program_zeroPrice {σ : Signature} {n w : Nat} (p : Program σ n w) :
    p.oracleCost (fun _ => 0) = 0 := by
  induction p <;> simp_all [Program.oracleCost]

theorem exactCost_of_zeroBudget {σ : Signature} (sem : Semantics σ) {n m : Nat}
    (c : Circuit σ n m) (price : σ.Op → Nat) (hz : c.program.oracleCost price=0) (x : Bits n) :
    c.ExactCost price x 0 := by
  apply (Circuit.valid_iff sem price c x _).mpr
  intro path
  have h := c.program.execute_traceCost_le sem price x path
  rw [hz] at h
  exact Nat.eq_zero_of_le_zero h

variable {σ : Signature} {p d c length n : Nat}

def onceTest (prepare : NandArithmetic.Circuit (p+d) c)
    (queries : Fin (length+2) → Circuit σ c 1) (n : Nat)
    (verifyTable : NandArithmetic.Circuit (p+(length+2)*n) 1) :
    Circuit (sumSignature σ (hSignature p d)) p 1 :=
  publicTest (hCall σ p d) prepare (fun row => (queries row).inl (hSignature p d)) n verifyTable

set_option backward.isDefEq.respectTransparency false in
theorem onceTest_law (sem : Semantics σ) (H : Bits p → FiniteRealLaw (Bits d))
    (prepare : NandArithmetic.Circuit (p+d) c)
    (queries : Fin (length+2) → Circuit σ c 1) (n : Nat)
    (verifyTable : NandArithmetic.Circuit (p+(length+2)*n) 1) (x : Bits p) :
    (onceTest prepare queries n verifyTable).eval (sumSemantics sem (fun _ => H)) x =
      (H x).bind (fun desc =>
        (fixedKeySamples (fun row =>
          ((queries row).eval sem (prepare.eval (Fin.append x desc))).map (fun y => y 0)) n).map
            (fun table => verifyTable.eval (Fin.append x (CountExtractorCircuit.flatten table)))) := by
  rw [onceTest,publicTest_law]
  simp only [hCall,Circuit.eval_oracle,sumSemantics,Circuit.eval_inl,leftSemantics_sum]

theorem onceTest_Hbudget (prepare : NandArithmetic.Circuit (p+d) c)
    (queries : Fin (length+2) → Circuit σ c 1) (n : Nat)
    (verifyTable : NandArithmetic.Circuit (p+(length+2)*n) 1) :
    (onceTest prepare queries n verifyTable).program.oracleCost hPrice = 1 := by
  rw [onceTest,publicTest_cost]
  simp only [hCall,Circuit.oracleCost_inl]
  change 1 + ∑ row, n*(queries row).program.oracleCost (fun _ => 0) = 1
  simp only [program_zeroPrice, mul_zero,Finset.sum_const_zero,Nat.add_zero]

set_option maxHeartbeats 1000000 in
/-- A complete-path statement, including zero-probability branches. The one H
invocation is enabled unconditionally and queries have no H instruction. -/
theorem onceTest_Hexact (sem : Semantics (sumSignature σ (hSignature p d)))
    (prepare : NandArithmetic.Circuit (p+d) c)
    (queries : Fin (length+2) → Circuit σ c 1) (n : Nat)
    (verifyTable : NandArithmetic.Circuit (p+(length+2)*n) 1) (x : Bits p) :
    (onceTest prepare queries n verifyTable).ExactCost hPrice x 1 := by
  let qs := fun row => (queries row).inl (hSignature p d)
  let rest := (Circuit.ofNand (σ := sumSignature σ (hSignature p d)) prepare).comp (sampleTable qs n)
  have hr : rest.program.oracleCost hPrice = 0 := by
    simp only [rest,Circuit.oracleCost_comp,Circuit.ofNand,Program.oracleCost_ofNand,
      cost_sampleTable,qs,Circuit.oracleCost_inl]
    change 0 + ∑ row, n*(queries row).program.oracleCost (fun _ => 0) = 0
    simp only [program_zeroPrice,mul_zero,Finset.sum_const_zero,Nat.zero_add]
  have hp : ((hCall σ p d).keepInput.comp rest).ExactCost hPrice x 1 := by
    have hh : (hCall σ p d).keepInput.ExactCost hPrice x 1 := by
      rw [Circuit.exactCost_keepInput]
      exact Circuit.exactCost_oracle (σ := sumSignature σ (hSignature p d)) hPrice (Sum.inr ()) x
    simpa only [Nat.add_zero] using Circuit.exactCost_comp hPrice (hCall σ p d).keepInput rest x 1 0 hh
      (fun y => exactCost_of_zeroBudget sem rest hPrice hr y)
  change (((hCall σ p d).keepInput.comp rest).keepInput.comp
    (Circuit.ofNand verifyTable)).ExactCost hPrice x 1
  have hv (y : Bits (p+(length+2)*n)) :
      (Circuit.ofNand (σ := sumSignature σ (hSignature p d)) verifyTable).ExactCost hPrice y 0 := by
    apply exactCost_of_zeroBudget sem _ hPrice _ y
    exact Program.oracleCost_ofNand hPrice verifyTable.program
  simpa only [Nat.add_zero] using Circuit.exactCost_comp hPrice
    ((hCall σ p d).keepInput.comp rest).keepInput (Circuit.ofNand verifyTable) x 1 0
    ((Circuit.exactCost_keepInput hPrice ((hCall σ p d).keepInput.comp rest) x 1).mpr hp) hv

theorem onceTest_Htrace (sem : Semantics (sumSignature σ (hSignature p d)))
    (prepare : NandArithmetic.Circuit (p+d) c)
    (queries : Fin (length+2) → Circuit σ c 1) (n : Nat)
    (verifyTable : NandArithmetic.Circuit (p+(length+2)*n) 1) (x : Bits p)
    (path : ((onceTest prepare queries n verifyTable).execute sem x).Space) :
    traceCost (fun e => hPrice e.1) (((onceTest prepare queries n verifyTable).execute sem x).events path) = 1 :=
  Circuit.ExactCost.sound sem hPrice _ x 1 (onceTest_Hexact sem prepare queries n verifyTable x) path

end NuSeal.EncodedExtractionController
