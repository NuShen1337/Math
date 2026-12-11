import Theoretical.Source.CountVerifierTM2
import Theoretical.Circuits.NandMachineFamilyResources

/-!
# Nonuniform polynomial count-and-verify machine families

Polynomial bounds on the public statement dimensions, bit widths, capacity,
and sample count imply bounds on the one actual count-and-verify NAND graph,
its physically written literals, its complete serialized control, and its
executed transition count. The final output is the original raw KE relation
applied to the exact count extractor, for every raw statement and sample table.

The family is nonuniform: these bounds do not implement a uniform public-
parameter-to-program generator, sample/query controller, or quantum backend.
No polynomial clock, successful estimate, or canonical statement is assumed.
-/
set_option maxRecDepth 1024
set_option maxHeartbeats 2000000

namespace NuSeal.CountVerifierTM2Resources
open NandArithmetic KEStatementEncoding CountVerifierCircuit WrapperResources
open NandMachineFamilyResources Turing

/-- The existing raw-relation gate polynomial is closed under polynomial public
parameter families, without expanding a truth table or assuming its clock. -/
theorem gatePolynomial_polynomiallyBounded
    {rows coefficients fieldBits magnitudeBits capacity : Nat → Nat}
    (hr : PolynomiallyBounded rows) (hc : PolynomiallyBounded coefficients)
    (hf : PolynomiallyBounded fieldBits) (hm : PolynomiallyBounded magnitudeBits)
    (hκ : PolynomiallyBounded capacity) :
    PolynomiallyBounded (fun N => KERelationCircuit.gatePolynomial
      (rows N) (coefficients N) (fieldBits N) (magnitudeBits N) (capacity N)) := by
  unfold KERelationCircuit.gatePolynomial
  exact (polynomiallyBounded_add
      (polynomiallyBounded_add
        (polynomiallyBounded_add
          (polynomiallyBounded_add
            (polynomiallyBounded_add
              (polynomiallyBounded_add
                (polynomiallyBounded_add
                  (polynomiallyBounded_add
                    (polynomiallyBounded_add
                      (polynomiallyBounded_add
                        (polynomiallyBounded_mul
                          (polynomiallyBounded_const 5)
                          (polynomiallyBounded_add
                            (polynomiallyBounded_mul (polynomiallyBounded_const 40) hf)
                            (polynomiallyBounded_const 6)))
                        (polynomiallyBounded_mul
                          hr
                          (polynomiallyBounded_add
                            (polynomiallyBounded_mul
                              hc
                              (polynomiallyBounded_add
                                (polynomiallyBounded_mul (polynomiallyBounded_const 20) hf)
                                (polynomiallyBounded_const 3)))
                            (polynomiallyBounded_const 2))))
                      (polynomiallyBounded_mul
                        hr
                        (polynomiallyBounded_add
                          (polynomiallyBounded_mul (polynomiallyBounded_const 20) hf)
                          (polynomiallyBounded_const 3))))
                    (polynomiallyBounded_mul (polynomiallyBounded_const 3) hκ))
                  (polynomiallyBounded_const 6))
                (polynomiallyBounded_mul
                  hc
                  (polynomiallyBounded_add
                    (polynomiallyBounded_mul (polynomiallyBounded_const 40) hm)
                    (polynomiallyBounded_const 7))))
              (polynomiallyBounded_mul
                hc
                (polynomiallyBounded_add
                  (polynomiallyBounded_add
                    (polynomiallyBounded_mul
                      (polynomiallyBounded_mul (polynomiallyBounded_const 21) hm)
                      (polynomiallyBounded_add
                        (polynomiallyBounded_mul (polynomiallyBounded_const 2) hm)
                        (polynomiallyBounded_const 1)))
                    (polynomiallyBounded_const 3))
                  (polynomiallyBounded_mul
                    (polynomiallyBounded_const 19)
                    (polynomiallyBounded_add
                      (polynomiallyBounded_add
                        (polynomiallyBounded_mul (polynomiallyBounded_const 2) hm)
                        (polynomiallyBounded_mul (polynomiallyBounded_const 2) hc))
                      (polynomiallyBounded_const 2))))))
            (polynomiallyBounded_mul
              (polynomiallyBounded_const 20)
              (polynomiallyBounded_add
                (polynomiallyBounded_add
                  (polynomiallyBounded_mul (polynomiallyBounded_const 2) hm)
                  (polynomiallyBounded_mul (polynomiallyBounded_const 2) hc))
                (polynomiallyBounded_const 2))))
          (polynomiallyBounded_const 6))
        (polynomiallyBounded_mul
          hr
          (polynomiallyBounded_add
            (polynomiallyBounded_add
              (polynomiallyBounded_mul
                (polynomiallyBounded_const 4)
                (polynomiallyBounded_add
                  (polynomiallyBounded_add
                    (polynomiallyBounded_mul
                      (polynomiallyBounded_add hc (polynomiallyBounded_const 1))
                      (polynomiallyBounded_add
                        (polynomiallyBounded_add
                          (polynomiallyBounded_add
                            (polynomiallyBounded_mul
                              (polynomiallyBounded_mul (polynomiallyBounded_const 21) hm)
                              (polynomiallyBounded_add
                                (polynomiallyBounded_add hf hm)
                                (polynomiallyBounded_const 1)))
                            (polynomiallyBounded_mul
                              (polynomiallyBounded_const 2)
                              (polynomiallyBounded_add hf hm)))
                          (polynomiallyBounded_const 3))
                        (polynomiallyBounded_mul
                          (polynomiallyBounded_const 19)
                          (polynomiallyBounded_add
                            (polynomiallyBounded_add (polynomiallyBounded_add hf hm) hc)
                            (polynomiallyBounded_const 2)))))
                    (polynomiallyBounded_const 2))
                  (polynomiallyBounded_mul
                    (polynomiallyBounded_add
                      (polynomiallyBounded_add (polynomiallyBounded_add hf hm) hc)
                      (polynomiallyBounded_const 2))
                    (polynomiallyBounded_add
                      (polynomiallyBounded_mul
                        (polynomiallyBounded_const 48)
                        (polynomiallyBounded_add hf (polynomiallyBounded_const 1)))
                      (polynomiallyBounded_const 2)))))
              (polynomiallyBounded_mul
                (polynomiallyBounded_const 40)
                (polynomiallyBounded_add hf (polynomiallyBounded_const 1))))
            (polynomiallyBounded_const 4))))
      (polynomiallyBounded_const 4))

section PublicFamilies
variable {p : Nat → Layout} {κ n : Nat → Nat}
  (hr : PolynomiallyBounded (fun N => (p N).rows))
  (hc : PolynomiallyBounded (fun N => (p N).coefficients))
  (hf : PolynomiallyBounded (fun N => fieldWidth (p N)))
  (hm : PolynomiallyBounded (fun N => SourceEncoding.magnitudeWidth (p N).radius))
  (hκ : PolynomiallyBounded κ) (hs : PolynomiallyBounded n)

include hc hm

/-- The sign/magnitude witness length is derived from public widths. -/
theorem witnessLength_polynomiallyBounded :
    PolynomiallyBounded (fun N => witnessLength (p N)) := by
  simpa only [witnessLength, KEWitnessEncoding.witnessLength,
    KEWitnessEncoding.payloadLength, SourceEncoding.bitLength, Nat.mul_one] using
      polynomiallyBounded_add
        (polynomiallyBounded_mul hc (polynomiallyBounded_add hm (polynomiallyBounded_const 1)))
        (polynomiallyBounded_const 1)

include hκ hs

/-- Every ordinary raw statement bit and every sample-table bit is charged. -/
theorem inputs_polynomiallyBounded :
    PolynomiallyBounded (fun N => inputs (p N) (κ N) (n N)) := by
  exact polynomiallyBounded_add hκ
    (polynomiallyBounded_mul
      (polynomiallyBounded_add (witnessLength_polynomiallyBounded hc hm)
        (polynomiallyBounded_const 2)) hs)

include hr hf

/-- The combined graph's explicit gate envelope is polynomial in the index. -/
theorem gateBudget_polynomiallyBounded :
    PolynomiallyBounded (fun N => gateBudget (p N) (κ N) (n N)) := by
  have hw := witnessLength_polynomiallyBounded hc hm
  have hv := gatePolynomial_polynomiallyBounded hr hc hf hm hκ
  unfold gateBudget CountExtractorCircuit.gateBudget
  exact (polynomiallyBounded_add
      (polynomiallyBounded_add
        (polynomiallyBounded_add
          (polynomiallyBounded_const 3)
          (polynomiallyBounded_mul
            hw
            (polynomiallyBounded_add
              (polynomiallyBounded_add
                (polynomiallyBounded_mul
                  (polynomiallyBounded_mul (polynomiallyBounded_const 114) hs)
                  (polynomiallyBounded_add hs (polynomiallyBounded_const 1)))
                (polynomiallyBounded_mul
                  (polynomiallyBounded_const 156)
                  (polynomiallyBounded_add hs (polynomiallyBounded_const 1))))
              (polynomiallyBounded_const 1))))
        (polynomiallyBounded_const 3))
      hv)

/-- Explicit charged framing/advice envelope, with one final output bit. -/
theorem literalBudget_polynomiallyBounded :
    PolynomiallyBounded (fun N => CountVerifierTM2.literalBudget (p N) (κ N) (n N)) := by
  have hi := inputs_polynomiallyBounded hc hm hκ hs
  have hg := gateBudget_polynomiallyBounded hr hc hf hm hκ hs
  unfold CountVerifierTM2.literalBudget
  exact (polynomiallyBounded_add
      (polynomiallyBounded_add
        (polynomiallyBounded_add
          hi
          (polynomiallyBounded_mul
            hg
            (polynomiallyBounded_add
              (polynomiallyBounded_mul (polynomiallyBounded_const 2) (polynomiallyBounded_add hi hg))
              (polynomiallyBounded_const 3))))
        (polynomiallyBounded_add (polynomiallyBounded_add hi hg) (polynomiallyBounded_const 2)))
      (polynomiallyBounded_const 3))

/-- Includes all finite callback tables and the actual start-label encoding. -/
theorem controlBudget_polynomiallyBounded :
    PolynomiallyBounded (fun N => CountVerifierTM2.controlBudget (p N) (κ N) (n N)) := by
  exact polynomiallyBounded_mul (polynomiallyBounded_const 434)
    (polynomiallyBounded_pow
      (polynomiallyBounded_add (literalBudget_polynomiallyBounded hr hc hf hm hκ hs)
        (polynomiallyBounded_const 30)) 2)

/-- The numerical execution envelope is derived solely from public sizes. -/
theorem timeBudget_polynomiallyBounded :
    PolynomiallyBounded (fun N => CountVerifierTM2.timeBudget (p N) (κ N) (n N)) := by
  exact polynomiallyBounded_mul (polynomiallyBounded_const 24)
    (polynomiallyBounded_pow
      (polynomiallyBounded_add (inputs_polynomiallyBounded hc hm hκ hs)
        (literalBudget_polynomiallyBounded hr hc hf hm hκ hs)) 2)

variable (hn : ∀ N, 0 < n N)

/-- The actual combined graph, rather than a caller-supplied size certificate. -/
theorem circuit_gates_polynomiallyBounded :
    PolynomiallyBounded (fun N => (circuit (p N) (κ N) (n N) (hn N)).gates) := by
  exact polynomiallyBounded_of_le (gateBudget_polynomiallyBounded hr hc hf hm hκ hs)
    (fun N => circuit_gates_le (p N) (κ N) (n N) (hn N))

/-- Measured physical literals of the actual circuit family. -/
theorem circuit_literalSize_polynomiallyBounded :
    PolynomiallyBounded (fun N =>
      NandTM2Framing.literalSize (circuit (p N) (κ N) (n N) (hn N))) := by
  exact literalSize_polynomiallyBounded (fun N => circuit (p N) (κ N) (n N) (hn N))
    (inputs_polynomiallyBounded hc hm hκ hs)
    (circuit_gates_polynomiallyBounded hr hc hf hm hκ hs hn)
    (polynomiallyBounded_const 1)

/-- The full finite control is polynomial even though no program is in the input. -/
theorem circuit_controlBits_polynomiallyBounded :
    PolynomiallyBounded (fun N =>
      (ConcreteFramedVerifierTM2.controlBits (circuit (p N) (κ N) (n N) (hn N))).length) := by
  exact controlBits_polynomiallyBounded (fun N => circuit (p N) (κ N) (n N) (hn N))
    (inputs_polynomiallyBounded hc hm hκ hs)
    (circuit_gates_polynomiallyBounded hr hc hf hm hκ hs hn)
    (polynomiallyBounded_const 1)

/-- The bound applies to the transition count proved by the actual TM2 trace. -/
theorem circuit_totalClock_polynomiallyBounded :
    PolynomiallyBounded (fun N =>
      NandTM2Framing.totalClock (circuit (p N) (κ N) (n N) (hn N))) := by
  exact totalClock_polynomiallyBounded (fun N => circuit (p N) (κ N) (n N) (hn N))
    (inputs_polynomiallyBounded hc hm hκ hs)
    (circuit_gates_polynomiallyBounded hr hc hf hm hκ hs hn)
    (polynomiallyBounded_const 1)

/-- One fixed pair of monomials bounds complete control and all actual raw-bit
runs across the family. Malformed statements and every sample table are covered. -/
theorem exists_polynomial_raw_family_implementation :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (circuit (p N) (κ N) (n N) (hn N))).length ≤
        control.eval N ∧
      ∀ x : Fin (inputs (p N) (κ N) (n N)) → Bool,
        Nonempty (TM2OutputsInTime (CountVerifierTM2.machine (p N) (κ N) (n N) (hn N))
          (List.ofFn x)
          (some [rawR_KE (p N) (statement (p N) x) (countExtractor (samples (p N) x))])
          (clock.eval N)) := by
  obtain ⟨clock, ht⟩ := circuit_totalClock_polynomiallyBounded hr hc hf hm hκ hs hn
  obtain ⟨control, hctrl⟩ := circuit_controlBits_polynomiallyBounded hr hc hf hm hκ hs hn
  refine ⟨clock, control, fun N => ⟨hctrl N, fun x => ?_⟩⟩
  exact ⟨{
    steps := NandTM2Framing.totalClock (circuit (p N) (κ N) (n N) (hn N))
    evals_in_steps := CountVerifierTM2.raw_run (p N) (κ N) (n N) (hn N) x
    steps_le_m := ht N
  }⟩

/-- The same bound on unchanged typed raw statements and complete sample tables;
no padding validity, estimate quality, or probabilistic premise is required. -/
theorem exists_polynomial_family_implementation :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (circuit (p N) (κ N) (n N) (hn N))).length ≤
        control.eval N ∧
      ∀ (xi : StatementBits (κ N)) (table : Samples (p N) (n N)),
        Nonempty (TM2OutputsInTime (CountVerifierTM2.machine (p N) (κ N) (n N) (hn N))
          (List.ofFn (rawInputs (p N) xi table))
          (some [rawR_KE (p N) xi (countExtractor table)]) (clock.eval N)) := by
  obtain ⟨clock, control, h⟩ :=
    exists_polynomial_raw_family_implementation hr hc hf hm hκ hs hn
  refine ⟨clock, control, fun N => ⟨(h N).1, fun xi table => ?_⟩⟩
  simpa only [statement_rawInputs, samples_rawInputs] using
    (h N).2 (rawInputs (p N) xi table)

end PublicFamilies
end NuSeal.CountVerifierTM2Resources
