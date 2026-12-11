import Theoretical.Hierarchy.Advice.RawParityAffineModel
import Theoretical.Hierarchy.Advice.RawParityFixedTopology
import Theoretical.Hierarchy.Field.RawResidueQuery
import Theoretical.Hierarchy.Field.BinaryResidueInterpolation
import Theoretical.Hierarchy.Field.AffineLocalArithmetization

namespace NPOracle.RawParityWitnessVerifierTM

open BinaryResidue BinaryIrreducible LocalArithmetization LocalArithmetization.CoordinateCircuit

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

variable {h : Nat} (modulus : Coefficients h) [Fact (Irreducible (monicCandidate h modulus))]
variable [DecidableEq (Residue modulus)]

omit [DecidableEq (Residue modulus)] in
theorem affine_point_semantics (hh : 0 < h) (e : Coefficients h ≃ Residue modulus)
    (hmap : ∀ u, e u = quotientValue modulus u) {n : Nat} (source : Transcript n)
    (node : Coefficients h) (direction : Fin n → Coefficients h) (i : Fin n) :
    e (affinePointCode modulus source node direction i) = bit (source i) + e node * e (direction i) := by
  simp only [affinePointCode, hmap, quotient_add]
  have hb (b : Bool) : quotientValue modulus (encodedBit h b) = bit b := by
    cases b <;> simp [encodedBit, bit, quotient_zero, quotient_one hh]
  rw [hb]
  exact congrArg (bit (source i) + ·) (quotient_multiply hh modulus node (direction i))

theorem raw_coordinate_point_recovers (hh : 0 < h) (e : Coefficients h ≃ Residue modulus)
    (hmap : ∀ x, e x = quotientValue modulus x) (coords : Fin h → Residue modulus →+ ZMod 2)
    (hspec : ∀ x i, coords i (e x) = x i) (cs : List Constraint) (free : Nat) {n : Nat} (point : Fin n → Coefficients h) :
    e (unpackParityPoint (fun i => wordCircuitParity (rawResidueQuery free modulus i cs (List.ofFn point)))) =
      inputValue cs free (fun i => e (point i)) := by
  let trueValue := inputValue cs free (fun i => e (point i))
  apply e.symm.injective
  rw [e.symm_apply_apply]
  funext i
  have hcoord : coords i trueValue = e.symm trueValue i :=
    (congrArg (coords i) (e.apply_symm_apply trueValue).symm).trans (hspec _ _)
  change bit (wordCircuitParity (rawResidueQuery free modulus i cs (List.ofFn point))) = e.symm trueValue i
  rw [← hcoord]
  unfold wordCircuitParity
  rw [read_raw_residue_query]
  change bit (((∑ v : Wire free cs.length h → Bool,
    indicator ((compileResidue free modulus i cs (List.ofFn point)).eval v = true) 1) % 2) == 1) =
    coords i trueValue
  rw [compile_residue_accepting_count hh e hmap (coords i) i (fun x => hspec x i), ← coordinate_tail_is_parity]
  simp only [trueValue, inputValue, List.map_ofFn, Function.comp_def]

theorem parity_point_query_recovers (hh : 0 < h) (e : Coefficients h ≃ Residue modulus)
    (hmap : ∀ x, e x = quotientValue modulus x) (coords : Fin h → Residue modulus →+ ZMod 2)
    (hspec : ∀ x i, coords i (e x) = x i) (n : Nat) (point : Fin n → Coefficients h) :
    e (unpackParityPoint (fun i => wordCircuitParity (parityPointQuery n modulus point i))) =
      inputValue (parityConstraints n) (parityTailWidth n) (fun i => e (point i)) :=
  raw_coordinate_point_recovers modulus hh e hmap coords hspec (parityConstraints n) (parityTailWidth n) point

private theorem read_output_zero_one (hh : 0 < h) (modulus : Coefficients h) [Fact (Irreducible (monicCandidate h modulus))]
    (coeffs : Coefficients h) (answer : Bool) (he : quotientValue modulus coeffs = bit answer) :
    coefficientBit (coeffs ⟨0, hh⟩) = answer := by
  cases answer with
  | false =>
    have hz : coeffs = fun _ => 0 := (quotient_value_bijective modulus).injective (he.trans (quotient_zero modulus).symm)
    rw [hz]
    rfl
  | true =>
    have ho : coeffs = oneCoeffs h := (quotient_value_bijective modulus).injective (he.trans (quotient_one hh modulus).symm)
    rw [ho]
    rfl

/-- Exact self-reduction to one batch of the same raw parity language.
The executable query generation and binary interpolation agree with the
quotient-field line calculation on every direction. -/
theorem parity_affine_exact (hh : 0 < h) (e : Coefficients h ≃ Residue modulus)
    (hmap : ∀ x, e x = quotientValue modulus x) (coords : Fin h → Residue modulus →+ ZMod 2)
    (hspec : ∀ x i, coords i (e x) = x i) (word : List Bool)
    (nodes : Fin (degreeBound (parityConstraints word.length) + 1) → Coefficients h)
    (hnodes : Function.Injective nodes) (direction : Fin word.length → Coefficients h) :
    parityAffineOutput word.length modulus nodes
      (fun slot => wordCircuitParity (parityAffineQueries word.length modulus nodes word.get direction slot)) =
      wordCircuitParity word := by
  let n := word.length
  let cs := parityConstraints n
  let fieldNodes (j : Fin (degreeBound cs + 1)) := quotientValue modulus (nodes j)
  let samples (j : Fin (degreeBound cs + 1)) := unpackParityPoint
    (fun i => wordCircuitParity (parityPointQuery n modulus (affinePointCode modulus word.get (nodes j) direction) i))
  let embed (i : Fin n) : Residue modulus := bit (word.get i)
  let line (i : Fin n) : Residue modulus := e (direction i)
  have hfield : Function.Injective fieldNodes := (quotient_value_bijective modulus).injective.comp hnodes
  have hs (j : Fin (degreeBound cs + 1)) : quotientValue modulus (samples j) =
      inputValue cs (parityTailWidth n) (fun i => embed i + fieldNodes j * line i) := by
    rw [← hmap, show samples j = unpackParityPoint _ from rfl, parity_point_query_recovers modulus hh e hmap coords hspec]
    congr 1
    funext i
    rw [affine_point_semantics modulus hh e hmap]
    simp only [embed, line, hmap, fieldNodes]
  let : CharP (Residue modulus) 2 := ((AdjoinRoot.of (monicCandidate _ modulus)).charP_iff_charP 2).mp inferInstance
  have hg : (sampleInterpolation fieldNodes (fun j => quotientValue modulus (samples j))).eval 0 =
      bit (wordCircuitParity word) := by
    have hrecon := affine_reconstruction_exact cs (parityTailWidth n) fieldNodes hfield
      (fun j _ (_ : Unit) => quotientValue modulus (samples j)) embed line () hs
    change (sampleInterpolation fieldNodes (fun j => quotientValue modulus (samples j))).eval 0 = _ at hrecon
    refine hrecon.trans ?_
    change SumCheck.partialSum (traceValue cs) (List.ofFn embed) (parityTailWidth n) = _
    have hsource : List.ofFn embed = (List.ofFn word.get).map (bit (R := Residue modulus)) := by
      change List.ofFn ((bit (R := Residue modulus)) ∘ word.get) = _
      exact List.map_ofFn.symm
    rw [hsource]
    simpa only [cs, n, parityConstraints, parityTailWidth] using (fixed_topology_parity_extension (F := Residue modulus) word)
  have hvalue : quotientValue modulus (interpolateValue modulus nodes samples (fun _ => 0)) = bit (wordCircuitParity word) := by
    rw [quotient_interpolate_value hh, quotient_zero]
    exact hg
  rw [parityAffineOutput, dite_eq_left hh]
  have htab (j : Fin (degreeBound cs + 1)) :
      unpackParityPoint (fun i => wordCircuitParity (parityAffineQueries n modulus nodes word.get direction (finProdFinEquiv (j, i)))) =
        samples j := by simp [parityAffineQueries, samples]
  have heval := congrArg (fun fs => coefficientBit ((interpolateValue modulus nodes fs (fun _ => 0)) ⟨0, hh⟩))
    (funext htab)
  exact heval.trans (read_output_zero_one hh modulus _ _ hvalue)

end NPOracle.RawParityWitnessVerifierTM
