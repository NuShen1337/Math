import Theoretical.Primitives.GCProgramSerializationResources

/-!
# Full polynomial time and finite control for exact GC data-to-code machines

The only family hypotheses are polynomial public dimensions and the primitive
syntax gate capacities. Secret masks, images, tapes and results remain ordinary
inputs to the same machine. Public-N uniform generation and the surrounding
randomized/quantum controller are separate obligations.
-/
namespace NuSeal.GCProgramSerialization
open NandArithmetic GarblingCircuit WrapperResources NandMachineFamilyResources

attribute [local irreducible] generator programTemplate

section Family
variable (a r k fg cg : Nat → Nat)
    (ha : PolynomiallyBounded a) (hr : PolynomiallyBounded r)
    (hk : PolynomiallyBounded k) (hf : PolynomiallyBounded fg) (hc : PolynomiallyBounded cg)

include ha hr hk in
theorem dataLength_polynomiallyBounded :
    PolynomiallyBounded (fun N => dataLength (a N) (r N) (k N)) := by
  unfold dataLength
  exact polynomiallyBounded_add (polynomiallyBounded_const 1)
    (polynomiallyBounded_add ha
      (polynomiallyBounded_add
        (polynomiallyBounded_mul ha (polynomiallyBounded_mul (polynomiallyBounded_const 2) hk))
        (polynomiallyBounded_add ha
          (polynomiallyBounded_add (polynomiallyBounded_mul ha hr)
            (polynomiallyBounded_add (polynomiallyBounded_const 2) ha)))))

include ha hr in
theorem rawInputLength_polynomiallyBounded :
    PolynomiallyBounded (fun N => a N*(1+r N)+2) :=
  polynomiallyBounded_add
    (polynomiallyBounded_mul ha (polynomiallyBounded_add (polynomiallyBounded_const 1) hr))
    (polynomiallyBounded_const 2)

include ha hk hf hc in
theorem gateCapacity_polynomiallyBounded :
    PolynomiallyBounded (fun N => gateCapacity (a N) (k N) 2 (fg N) (cg N)) := by
  unfold gateCapacity
  exact polynomiallyBounded_add
    (polynomiallyBounded_add
      (polynomiallyBounded_add
        (polynomiallyBounded_mul (polynomiallyBounded_mul ha hk)
          (polynomiallyBounded_add hf (polynomiallyBounded_const 16)))
        (polynomiallyBounded_mul (polynomiallyBounded_const 9) ha)) hc)
    (polynomiallyBounded_const 4)

include ha hr hk hf hc in
theorem serializationBound_polynomiallyBounded :
    PolynomiallyBounded (fun N => serializationBound (a N) (r N) (k N) (fg N) (cg N)) := by
  have hd := dataLength_polynomiallyBounded a r k ha hr hk
  have hn := rawInputLength_polynomiallyBounded a r ha hr
  have ht := gateCapacity_polynomiallyBounded a k fg cg ha hk hf hc
  have hs : PolynomiallyBounded (fun N =>
      templateSize (dataLength (a N) (r N) (k N)) (a N*(1+r N)+2)
        (a N) (k N) (fg N) (cg N) (cg N)) := by
    unfold templateSize
    exact polynomiallyBounded_add
      (polynomiallyBounded_add
        (polynomiallyBounded_add
          (polynomiallyBounded_add
            (polynomiallyBounded_add
              (polynomiallyBounded_mul (polynomiallyBounded_const 3) hd)
              (polynomiallyBounded_mul (polynomiallyBounded_const 14) hn))
            (polynomiallyBounded_const 62))
          (polynomiallyBounded_mul ha
            (polynomiallyBounded_add
              (polynomiallyBounded_add
                (polynomiallyBounded_add
                  (polynomiallyBounded_mul (polynomiallyBounded_const 2) hd)
                  (polynomiallyBounded_mul (polynomiallyBounded_const 19) hn))
                (polynomiallyBounded_const 65))
              (polynomiallyBounded_mul hk
                (polynomiallyBounded_add
                  (polynomiallyBounded_add
                    (polynomiallyBounded_add
                      (polynomiallyBounded_mul (polynomiallyBounded_const 4) hd)
                      (polynomiallyBounded_mul (polynomiallyBounded_const 27) hn))
                    (polynomiallyBounded_const 101))
                  (polynomiallyBounded_mul (polynomiallyBounded_const 3) hf)))))) hc)
      (polynomiallyBounded_mul (polynomiallyBounded_const 2) hc)
  have hcap : PolynomiallyBounded (fun N => templateCapacity (a N) (k N) (fg N) (cg N)) := by
    unfold templateCapacity
    exact polynomiallyBounded_add
      (polynomiallyBounded_add
        (polynomiallyBounded_add
          (polynomiallyBounded_mul (polynomiallyBounded_mul ha hk)
            (polynomiallyBounded_add
              (polynomiallyBounded_mul (polynomiallyBounded_const 2) hf)
              (polynomiallyBounded_const 23)))
          (polynomiallyBounded_mul (polynomiallyBounded_const 12) ha)) hc)
      (polynomiallyBounded_const 8)
  unfold serializationBound generatorBound
  exact polynomiallyBounded_mul (polynomiallyBounded_const 3)
    (polynomiallyBounded_add
      (polynomiallyBounded_add
        (polynomiallyBounded_mul (polynomiallyBounded_const 1000)
          (polynomiallyBounded_pow
            (polynomiallyBounded_add (polynomiallyBounded_add hn hs)
              (polynomiallyBounded_const 3)) 6))
        (polynomiallyBounded_const 3))
      (polynomiallyBounded_mul
        (polynomiallyBounded_mul
          (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) ht)
            (polynomiallyBounded_const 1))
          (polynomiallyBounded_add hn ht))
        (polynomiallyBounded_add
          (polynomiallyBounded_mul (polynomiallyBounded_const 5) hcap)
          (polynomiallyBounded_const 10))))

include ha hr hk hf hc in
theorem descriptionLength_polynomiallyBounded :
    PolynomiallyBounded (fun N => descriptionLength (a N) (r N) (k N) 2 (fg N) (cg N)) := by
  have hn := rawInputLength_polynomiallyBounded a r ha hr
  have ht := gateCapacity_polynomiallyBounded a k fg cg ha hk hf hc
  simp_rw [descriptionLength_polynomial]
  exact polynomiallyBounded_mul
    (polynomiallyBounded_mul (polynomiallyBounded_const 3)
      (polynomiallyBounded_add
        (polynomiallyBounded_mul (polynomiallyBounded_const 2) ht)
        (polynomiallyBounded_const 1)))
    (polynomiallyBounded_add hn ht)

variable (f : ∀ N, Bounded (1+r N) (k N) (fg N)) (c : ∀ N, OptionCircuit (a N) (cg N))

include ha hr hk hf hc in
theorem ordinaryGenerator_gates_polynomiallyBounded :
    PolynomiallyBounded (fun N =>
      (generator (ordinaryControls (a N) (r N) (k N)) (dataSeed (a N) (r N) (k N)) (f N) (c N)).gates) := by
  exact polynomiallyBounded_of_le
    (serializationBound_polynomiallyBounded a r k fg cg ha hr hk hf hc)
    (fun N => ordinaryGenerator_gates_le (f N) (c N))

include ha hr hk hf hc in
theorem computedGenerator_gates_polynomiallyBounded :
    PolynomiallyBounded (fun N =>
      (generator (computedControls (c N)) (dataSeed (a N) (r N) (k N)) (f N) (c N)).gates) := by
  exact polynomiallyBounded_of_le
    (serializationBound_polynomiallyBounded a r k fg cg ha hr hk hf hc)
    (fun N => computedGenerator_gates_le (f N) (c N))

include ha hr hk hf hc in
/-- Actual ordinary-data runs and complete serialized finite control, uniformly
bounded in N. The emitted word is the original three-DAG code descriptor. -/
theorem ordinary_family_implementation :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits
        (generator (ordinaryControls (a N) (r N) (k N))
          (dataSeed (a N) (r N) (k N)) (f N) (c N))).length ≤ control.eval N ∧
      ∀ x : Bits (dataLength (a N) (r N) (k N)),
        Nonempty (Turing.TM2OutputsInTime
          (machine (ordinaryControls (a N) (r N) (k N))
            (dataSeed (a N) (r N) (k N)) (f N) (c N))
          (List.ofFn x)
          (some (List.ofFn (description (optionCode (f N)
            ((ordinaryControls (a N) (r N) (k N)).program (c N) x)))))
          (clock.eval N)) := by
  obtain ⟨clock, control, h⟩ := exists_polynomial_family_implementation
    (fun N => generator (ordinaryControls (a N) (r N) (k N))
      (dataSeed (a N) (r N) (k N)) (f N) (c N))
    (dataLength_polynomiallyBounded a r k ha hr hk)
    (ordinaryGenerator_gates_polynomiallyBounded a r k fg cg ha hr hk hf hc f c)
    (descriptionLength_polynomiallyBounded a r k fg cg ha hr hk hf hc)
  refine ⟨clock, control, fun N => ⟨(h N).1, fun x => ?_⟩⟩
  have hx := (h N).2 x
  rw [generator_exact] at hx
  exact hx

include ha hr hk hf hc in
/-- Here the dummy constant is computed by C_KE, while f computes selected
receiver images. Neither is supplied as a semantic callback or result oracle. -/
theorem computed_family_implementation :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits
        (generator (computedControls (c N))
          (dataSeed (a N) (r N) (k N)) (f N) (c N))).length ≤ control.eval N ∧
      ∀ branch mask images tags selected result input,
        Nonempty (Turing.TM2OutputsInTime
          (machine (computedControls (c N))
            (dataSeed (a N) (r N) (k N)) (f N) (c N))
          (List.ofFn (dataBits branch mask images tags selected result input))
          (some (List.ofFn (description (optionCode (f N)
            (if branch then .image (c N) mask images
            else .guard (evaluateOption (c N) input) tags selected)))))
          (clock.eval N)) := by
  obtain ⟨clock, control, h⟩ := exists_polynomial_family_implementation
    (fun N => generator (computedControls (c N))
      (dataSeed (a N) (r N) (k N)) (f N) (c N))
    (dataLength_polynomiallyBounded a r k ha hr hk)
    (computedGenerator_gates_polynomiallyBounded a r k fg cg ha hr hk hf hc f c)
    (descriptionLength_polynomiallyBounded a r k fg cg ha hr hk hf hc)
  refine ⟨clock, control, fun N => ⟨(h N).1, ?_⟩⟩
  intro branch mask images tags selected result input
  have hx := (h N).2 (dataBits branch mask images tags selected result input)
  rw [computedGenerator_exact] at hx
  exact hx

end Family
end NuSeal.GCProgramSerialization
