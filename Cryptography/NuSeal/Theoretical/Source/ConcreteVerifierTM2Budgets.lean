import Theoretical.Source.ConcreteVerifierTM2Schedule

/-! # Public polynomial clocks for the actual standard-machine verifier leaves -/
namespace NuSeal.ConcreteVerifierTM2
open NandArithmetic KEStatementEncoding

/-- A fixed polynomial, charging unary program representation as well as input. -/
def publicClock (inputs gateCap outputs : Nat) : Nat :=
  18 * (2*inputs + gateCap*(2*(inputs+gateCap)+3) + outputs*(inputs+gateCap+2) + 3)^2

/-- Any independently proved gate cap yields a concrete TM2 clock, with no
execution-time premise. The encoded input itself is actually read by the machine. -/
theorem circuit_time_le_publicClock {n k : Nat} (c : Circuit n k) (cap : Nat)
    (hcap : c.gates ≤ cap) (x : Fin n → Bool) : NandTM2.totalClock c ≤ publicClock n cap k := by
  have he := NandTM2.encodeInput_length_le c x
  have hmul : c.gates*(2*(n+c.gates)+3) ≤ cap*(2*(n+cap)+3) :=
    Nat.mul_le_mul hcap (by omega)
  have hout : k*(n+c.gates+2) ≤ k*(n+cap+2) := Nat.mul_le_mul_left k (by omega)
  have hl : (NandTM2.encodeInput c x).length ≤
      2*n + cap*(2*(n+cap)+3) + k*(n+cap+2) + 3 := by omega
  exact (NandTM2.totalClock_le_encodedLength c x).trans
    (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left hl 2))

/-- Literal raw relation-verifier public polynomial, using the already derived
polynomial gate expression instead of a caller-side gate/count hypothesis. -/
theorem raw_relation_time_le_public_polynomial (p : Layout) (κ : Nat) :
    NandTM2.totalClock (KERelationCircuit.relationCircuit p κ) ≤
      publicClock (KERelationCircuit.inputs p κ)
        (KERelationCircuit.gatePolynomial p.rows p.coefficients (fieldWidth p)
          (SourceEncoding.magnitudeWidth p.radius) κ) 1 :=
  circuit_time_le_publicClock _ _ (KERelationCircuit.relationCircuit_polynomial_bound p κ)
    (fun _ => false)

/-- The single graph used for all baseline/probe queries has this genuine TM2 clock. -/
theorem common_ke_time_le_public_polynomial (p : Layout) (κ : Nat) :
    NandTM2.totalClock (KESelectorCircuit.C_KE p κ) ≤
      publicClock (KESelectorCircuit.inputs κ (KESelectorCircuit.witnessLength p))
        (KESelectorCircuit.gatePolynomial p.rows p.coefficients (fieldWidth p)
          (SourceEncoding.magnitudeWidth p.radius) κ) 2 :=
  circuit_time_le_publicClock _ _ (KESelectorCircuit.C_KE_polynomial_bound p κ)
    (fun _ => false)

/-- Every completed actual relation-verification macro obeys the same polynomial. -/
theorem relationStep_public_polynomial (p : Layout) (κ : Nat)
    (op : WrapperResources.Operation) (s : NandTM2.Cfg) (time : Nat) (s' : NandTM2.Cfg)
    (h : RelationStep p κ op s time s') :
    time ≤ publicClock (KERelationCircuit.inputs p κ)
      (KERelationCircuit.gatePolynomial p.rows p.coefficients (fieldWidth p)
        (SourceEncoding.magnitudeWidth p.radius) κ) 1 := by
  obtain ⟨_,bits,w,out,rfl,rfl,hrun⟩ := h
  rw [(raw_relation_completed p κ bits w time out hrun).1]
  exact raw_relation_time_le_public_polynomial p κ

end NuSeal.ConcreteVerifierTM2
