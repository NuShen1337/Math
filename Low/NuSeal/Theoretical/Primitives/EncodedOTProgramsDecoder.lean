import Theoretical.Primitives.EncodedOTPrograms

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# Honest response-only decoder programs

Choice and receiver tape are fixed advice bits, each synthesized by genuine
NAND gates from one extra fair seed wire. Both seed values give the same result,
including when the response and receiver tape are empty. The supplied honest
decoder circuit is appended exactly once; its target law is then a theorem.
-/
namespace NuSeal.EncodedOTPrograms
open EncodedOracleDAG FiniteRealLaw
open scoped BigOperators

def fixedDecoderPrepare {r responseWidth : Nat} (choice : Bool) (tape : Bits r) :
    NandArithmetic.Circuit (responseWidth + 1) (1 + (r + responseWidth)) :=
  ((ClassicalOracleBackend.Gates.constant choice).relabel (fun _ => Fin.last responseWidth)).fanout
    ((ClassicalOracleBackend.Gates.bundle r (fun i =>
      (ClassicalOracleBackend.Gates.constant (tape i)).relabel (fun _ => Fin.last responseWidth))).fanout
        (NandArithmetic.Circuit.select (Fin.castAdd 1)))

theorem eval_fixedDecoderPrepare {r responseWidth : Nat} (choice : Bool) (tape : Bits r)
    (response : Bits responseWidth) (seed : Bits 1) :
    (fixedDecoderPrepare choice tape).eval (Fin.append response seed) =
      decoderInput choice tape response := by
  simp only [fixedDecoderPrepare, NandArithmetic.Circuit.eval_fanout,
    NandArithmetic.Circuit.eval_relabel, ClassicalOracleBackend.Gates.eval_bundle,
    NandArithmetic.Circuit.eval_select]
  have hchoice : (ClassicalOracleBackend.Gates.constant choice).eval
      ((Fin.append response seed) ∘ fun _ : Fin 1 => Fin.last responseWidth) =
        fun _ : Fin 1 => choice := by funext i; simp
  rw [hchoice]
  simp [decoderInput, Function.comp_def]

theorem fixedDecoderPrepare_gates_le {r responseWidth : Nat}
    (choice : Bool) (tape : Bits r) :
    (fixedDecoderPrepare (responseWidth := responseWidth) choice tape).gates ≤ 3 * (1 + r) := by
  have hc (bit : Bool) : ClassicalOracleBackend.Gates.constantCost bit ≤ 3 := by
    cases bit <;> decide
  have hs : (∑ i, ClassicalOracleBackend.Gates.constantCost (tape i)) ≤ 3 * r := by
    calc
      _ ≤ ∑ _ : Fin r, 3 := Finset.sum_le_sum (fun _ _ => hc _)
      _ = _ := by simp [Nat.mul_comm]
  simp only [fixedDecoderPrepare, NandArithmetic.Circuit.gates_fanout,
    NandArithmetic.Circuit.gates_relabel, ClassicalOracleBackend.Gates.gates_constant,
    ClassicalOracleBackend.Gates.gates_bundle, NandArithmetic.Circuit.gates_select]
  have := hc choice
  omega

namespace Programs
variable {r s keyWidth responseWidth : Nat}

def fixedDecoderClassical (p : Programs r s keyWidth responseWidth)
    (choice : Bool) (tape : Bits r) : ClassicalOracleBackend.Primitive responseWidth 1 :=
  ⟨1, (fixedDecoderPrepare choice tape).comp p.decoderCircuit⟩

theorem fixedDecoderClassical_run (p : Programs r s keyWidth responseWidth)
    (choice : Bool) (tape : Bits r) (response : Bits responseWidth) (seed : Bits 1) :
    (p.fixedDecoderClassical choice tape).run response seed =
      fun _ : Fin 1 => p.decode choice tape response := by
  change ((fixedDecoderPrepare choice tape).comp p.decoderCircuit).eval
    (Fin.append response seed) = _
  rw [NandArithmetic.Circuit.eval_comp, eval_fixedDecoderPrepare]
  funext i
  rw [Subsingleton.elim i 0]
  rfl

theorem fixedDecoderClassical_gates_le (p : Programs r s keyWidth responseWidth)
    (choice : Bool) (tape : Bits r) :
    (p.fixedDecoderClassical choice tape).circuit.gates ≤
      3 * (1 + r) + p.decoderCircuit.gates := by
  change ((fixedDecoderPrepare choice tape).comp p.decoderCircuit).gates ≤ _
  rw [NandArithmetic.Circuit.gates_comp]
  exact Nat.add_le_add_right (fixedDecoderPrepare_gates_le choice tape) _

theorem fixedDecoderClassical_law (p : Programs r s keyWidth responseWidth)
    (choice : Bool) (tape : Bits r) (response : Bits responseWidth) :
    (p.fixedDecoderClassical choice tape).law response =
      pure (fun _ : Fin 1 => p.decode choice tape response) := by
  apply eq_of_expect_eq
  intro test
  change ((uniform (Bits 1)).map
    ((p.fixedDecoderClassical choice tape).run response)).expect test = _
  simp only [expect_map, fixedDecoderClassical_run, expect_const, expect_pure]

def fixedDecoderQuantum (p : Programs r s keyWidth responseWidth)
    (choice : Bool) (tape : Bits r) : QuantumOracleBackend.Primitive responseWidth 1 :=
  QuantumOracleBackend.fromClassical (p.fixedDecoderClassical choice tape)

theorem fixedDecoderQuantum_law (p : Programs r s keyWidth responseWidth)
    (hcorrect : p.Correct) (choice : Bool) (tape : Bits r) (response : Bits responseWidth) :
    (p.fixedDecoderQuantum choice tape).law response =
      pure (fun _ : Fin 1 => (p.toOT hcorrect).decode choice tape response) := by
  rw [fixedDecoderQuantum, QuantumOracleBackend.fromClassical_law, fixedDecoderClassical_law]
  rfl

end Programs
end NuSeal.EncodedOTPrograms
