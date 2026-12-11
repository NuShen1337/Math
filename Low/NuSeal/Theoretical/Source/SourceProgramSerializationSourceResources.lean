import Theoretical.Source.SourceProgramSerializationSourceTemplate
import Theoretical.Circuits.NandMachineFamilyResourcesSource
import Theoretical.Source.SourcePaddingCircuitOriginal
import Theoretical.Source.SourceProgramSerializationRecordBits

/-!
# Public polynomial resource parameters for the exact source template

The parameters below bound genuine template nodes, zero-gate selectors, both
sides of every choice, and fixed tests. They are the structural inputs to the
separate executed record assembler; no runtime is inferred from output length.
-/
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace NuSeal.SourceProgramSerialization
open NandArithmetic UniversalNand WrapperResources NandMachineFamilyResources

section Generic
variable (r d t B F : Nat → Nat)
    (hr : PolynomiallyBounded r) (hd : PolynomiallyBounded d) (ht : PolynomiallyBounded t)
    (hb : PolynomiallyBounded (fun N => SourceEncoding.magnitudeWidth (B N)))

theorem sourceDataLength_polynomiallyBounded (r t n : Nat → Nat)
    (hr : PolynomiallyBounded r) (ht : PolynomiallyBounded t) (hn : PolynomiallyBounded n) :
    PolynomiallyBounded (fun N => sourceDataLength (r N) (t N) (n N)) := by
  apply polynomiallyBounded_of_le (g := fun N =>
    t N*r N + 2*(n N+1)*n N + 5*n N+4)
  · repeat first
      | assumption
      | exact polynomiallyBounded_const _
      | apply polynomiallyBounded_add
      | apply polynomiallyBounded_mul
  · intro N
    exact sourceDataLength_le _ _ _

include hr hd ht hb in
theorem ordinarySourceTemplateSizeBound_polynomiallyBounded :
    PolynomiallyBounded (fun N => ordinarySourceTemplateSizeBound (r N) (d N) (t N) (B N)) := by
  have hn := source_wordLength_polynomiallyBounded r d B hr hd hb
  have hdata := sourceDataLength_polynomiallyBounded r t
    (fun N => SourceEncoding.bitLength (r N) (d N) (B N)) hr ht hn
  have hinput : PolynomiallyBounded (fun N => SourceCircuit.inputs (r N) (d N) (B N)) :=
    polynomiallyBounded_add hn (polynomiallyBounded_const 2)
  have hwork : PolynomiallyBounded (fun N => SourceCircuit.workWidth (r N) (d N) (B N)) := by
    unfold SourceCircuit.workWidth
    exact (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) hb) (polynomiallyBounded_mul hr hd)) hr) (polynomiallyBounded_const 2))
  have hsquare : PolynomiallyBounded (fun N => SourceCircuit.squareCost (B N)) := by
    unfold SourceCircuit.squareCost
    exact (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_mul (polynomiallyBounded_const 21) hb) (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) hb) (polynomiallyBounded_const 1))) (polynomiallyBounded_const 2))
  have hnorm : PolynomiallyBounded (fun N => SourceCircuit.normCost (r N) (d N) (B N)) := by
    unfold SourceCircuit.normCost
    exact (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_mul hr hd) (polynomiallyBounded_add (polynomiallyBounded_add hsquare (polynomiallyBounded_const 1)) (polynomiallyBounded_mul (polynomiallyBounded_const 19) hwork))) (polynomiallyBounded_const 2)) (polynomiallyBounded_mul (polynomiallyBounded_const 20) hwork))
  have hterm : PolynomiallyBounded (fun N => sourceRowTermSizeBound
      (sourceDataLength (r N) (t N) (SourceEncoding.bitLength (r N) (d N) (B N))) (r N) (d N) (B N)) := by
    unfold sourceRowTermSizeBound
    exact (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add hdata (polynomiallyBounded_mul (polynomiallyBounded_const 3) hinput)) (polynomiallyBounded_mul (polynomiallyBounded_const 3) hwork)) (polynomiallyBounded_mul (polynomiallyBounded_const 2) hb)) (polynomiallyBounded_const 6))
  have hsum : PolynomiallyBounded (fun N => sourceRowSumSizeBound
      (sourceDataLength (r N) (t N) (SourceEncoding.bitLength (r N) (d N) (B N))) (r N) (d N) (B N)) := by
    unfold sourceRowSumSizeBound
    dsimp only
    exact (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul hr hterm) (polynomiallyBounded_mul (polynomiallyBounded_const 2) (polynomiallyBounded_add (polynomiallyBounded_add hinput hwork) (polynomiallyBounded_const 2)))) (polynomiallyBounded_mul (polynomiallyBounded_add hr (polynomiallyBounded_const 1)) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 4) hinput) (polynomiallyBounded_mul (polynomiallyBounded_const 23) hwork)) (polynomiallyBounded_const 8))))
  have hrow : PolynomiallyBounded (fun N => sourceRowSizeBound
      (sourceDataLength (r N) (t N) (SourceEncoding.bitLength (r N) (d N) (B N))) (r N) (d N) (B N)) := by
    unfold sourceRowSizeBound
    exact (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 4) hsum) (polynomiallyBounded_mul (polynomiallyBounded_const 10) hinput)) (polynomiallyBounded_mul (polynomiallyBounded_const 44) hwork)) (polynomiallyBounded_const 27))
  have hrows : PolynomiallyBounded (fun N => sourceRowsSizeBound
      (sourceDataLength (r N) (t N) (SourceEncoding.bitLength (r N) (d N) (B N))) (r N) (d N) (t N) (B N)) := by
    unfold sourceRowsSizeBound
    exact (polynomiallyBounded_add (polynomiallyBounded_add hinput (polynomiallyBounded_const 2)) (polynomiallyBounded_mul (polynomiallyBounded_mul ht hd) (polynomiallyBounded_add (polynomiallyBounded_add hrow (polynomiallyBounded_mul (polynomiallyBounded_const 2) hinput)) (polynomiallyBounded_const 9))))
  have hcore : PolynomiallyBounded (fun N => sourceCoreSizeBound
      (sourceDataLength (r N) (t N) (SourceEncoding.bitLength (r N) (d N) (B N))) (r N) (d N) (t N) (B N)) := by
    unfold sourceCoreSizeBound
    exact (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add hrows (polynomiallyBounded_mul (polynomiallyBounded_mul hr hd) (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 40) hb) (polynomiallyBounded_const 7)))) hnorm) (polynomiallyBounded_mul (polynomiallyBounded_const 6) hinput)) (polynomiallyBounded_const 22))
  have hmask : PolynomiallyBounded (fun N => sourceMaskSize
      (sourceDataLength (r N) (t N) (SourceEncoding.bitLength (r N) (d N) (B N)))
      (SourceEncoding.bitLength (r N) (d N) (B N))) := by
    unfold sourceMaskSize
    exact (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 3) (polynomiallyBounded_add hn (polynomiallyBounded_const 2))) (polynomiallyBounded_const 5)) (polynomiallyBounded_mul hn (polynomiallyBounded_add (polynomiallyBounded_add hdata (polynomiallyBounded_mul (polynomiallyBounded_const 4) (polynomiallyBounded_add hn (polynomiallyBounded_const 2)))) (polynomiallyBounded_const 8))))
  have haffine : PolynomiallyBounded (fun N => sourceAffineRowSize
      (sourceDataLength (r N) (t N) (SourceEncoding.bitLength (r N) (d N) (B N)))
      (SourceEncoding.bitLength (r N) (d N) (B N))) := by
    unfold sourceAffineRowSize
    exact (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_add hn (polynomiallyBounded_const 1)) (polynomiallyBounded_add (polynomiallyBounded_add hdata (polynomiallyBounded_mul (polynomiallyBounded_const 3) (polynomiallyBounded_add hn (polynomiallyBounded_const 2)))) (polynomiallyBounded_const 6))) (polynomiallyBounded_mul hn (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) (polynomiallyBounded_add hn (polynomiallyBounded_const 2))) (polynomiallyBounded_const 11)))) (polynomiallyBounded_add hn (polynomiallyBounded_const 2))) (polynomiallyBounded_const 6))
  have hhash : PolynomiallyBounded (fun N => sourceHashSizeBound
      (sourceDataLength (r N) (t N) (SourceEncoding.bitLength (r N) (d N) (B N)))
      (SourceEncoding.bitLength (r N) (d N) (B N))) := by
    unfold sourceHashSizeBound
    exact (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add hn (polynomiallyBounded_const 2)) (polynomiallyBounded_const 2)) (polynomiallyBounded_mul (polynomiallyBounded_mul (polynomiallyBounded_const 2) (polynomiallyBounded_add hn (polynomiallyBounded_const 1))) (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add hdata (polynomiallyBounded_mul (polynomiallyBounded_const 2) (polynomiallyBounded_add hn (polynomiallyBounded_const 2)))) (polynomiallyBounded_const 4)) (polynomiallyBounded_mul (polynomiallyBounded_mul (polynomiallyBounded_const 2) (polynomiallyBounded_add hn (polynomiallyBounded_const 1))) (polynomiallyBounded_add (polynomiallyBounded_add haffine (polynomiallyBounded_mul (polynomiallyBounded_const 2) (polynomiallyBounded_add hn (polynomiallyBounded_const 2)))) (polynomiallyBounded_const 9))))))
  unfold ordinarySourceTemplateSizeBound
  dsimp only
  exact (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add hmask hcore) hhash) (polynomiallyBounded_mul (polynomiallyBounded_const 3) (polynomiallyBounded_add hn (polynomiallyBounded_const 2)))) (polynomiallyBounded_const 11))

include hr hd ht hb in
theorem ordinarySourceTemplate_size_polynomiallyBounded :
    PolynomiallyBounded (fun N => (ordinarySourceTemplate (r N) (d N) (t N) (B N) (F N)).size) := by
  exact polynomiallyBounded_of_le
    (ordinarySourceTemplateSizeBound_polynomiallyBounded r d t B hr hd ht hb)
    (fun N => size_ordinarySourceTemplate_le _ _ _ _ _)

include hr hd ht hb in
theorem ordinarySourceTemplate_capacity_polynomiallyBounded :
    PolynomiallyBounded (fun N => (ordinarySourceTemplate (r N) (d N) (t N) (B N) (F N)).capacity) :=
  polynomiallyBounded_of_le
    (ordinarySourceTemplate_size_polynomiallyBounded r d t B F hr hd ht hb)
    (fun _N => Template.capacity_le_size _)

theorem recordLength_polynomiallyBounded (n k cap : Nat → Nat)
    (hn : PolynomiallyBounded n) (hk : PolynomiallyBounded k) (hc : PolynomiallyBounded cap) :
    PolynomiallyBounded (fun N => recordLength (n N) (k N) (cap N)) := by
  unfold recordLength
  repeat first
    | assumption
    | exact polynomiallyBounded_const _
    | apply polynomiallyBounded_add
    | apply polynomiallyBounded_mul

include hr hd ht hb in
theorem ordinarySourceTemplate_recordLength_polynomiallyBounded :
    PolynomiallyBounded (fun N => recordLength (SourceEncoding.bitLength (r N) (d N) (B N)+2) 1
      (ordinarySourceTemplate (r N) (d N) (t N) (B N) (F N)).capacity) := by
  apply recordLength_polynomiallyBounded
  · exact polynomiallyBounded_add (source_wordLength_polynomiallyBounded r d B hr hd hb)
      (polynomiallyBounded_const 2)
  · exact polynomiallyBounded_const 1
  · exact ordinarySourceTemplate_capacity_polynomiallyBounded r d t B F hr hd ht hb

end Generic

/-- Total public parameter extensions; original N≥16 values are unchanged. -/
noncomputable def sourceFamilyRadius (N : Nat) : Nat :=
  if h : 16 ≤ N then (generatedSourceParameters N h).radius else 0

noncomputable def sourceFamilyScale (N : Nat) : Nat :=
  if h : 16 ≤ N then (generatedSourceParameters N h).scale else 1

theorem sourceFamilyMagnitude_polynomiallyBounded :
    PolynomiallyBounded (fun N => SourceEncoding.magnitudeWidth (sourceFamilyRadius N)) := by
  refine ⟨⟨4,1⟩, fun N => ?_⟩
  change SourceEncoding.magnitudeWidth (sourceFamilyRadius N) ≤ 4*(N+1)^1
  unfold sourceFamilyRadius
  split_ifs with h
  · have hm := SourcePaddingCircuit.original_magnitudeWidth_le N h
    simp only [pow_one]
    omega
  · simp [SourceEncoding.magnitudeWidth]

 theorem sourceRows_polynomiallyBounded : PolynomiallyBounded (fun N : Nat => N^2) := by
  refine ⟨⟨1,2⟩, fun N => ?_⟩
  change N^2 ≤ 1*(N+1)^2
  simp only [one_mul]
  exact Nat.pow_le_pow_left (by omega) 2

noncomputable def originalSourceTemplate (N : Nat) :=
  ordinarySourceTemplate (N^2) 256 (N^2) (sourceFamilyRadius N) (sourceFamilyScale N)

theorem originalSourceTemplate_size_polynomiallyBounded :
    PolynomiallyBounded (fun N => (originalSourceTemplate N).size) :=
  ordinarySourceTemplate_size_polynomiallyBounded (fun N => N^2) (fun _ => 256) (fun N => N^2)
    sourceFamilyRadius sourceFamilyScale sourceRows_polynomiallyBounded (polynomiallyBounded_const 256)
    sourceRows_polynomiallyBounded sourceFamilyMagnitude_polynomiallyBounded

theorem originalSourceDataLength_polynomiallyBounded :
    PolynomiallyBounded (fun N => sourceDataLength (N^2) (N^2)
      (SourceEncoding.bitLength (N^2) 256 (sourceFamilyRadius N))) :=
  sourceDataLength_polynomiallyBounded _ _ _ sourceRows_polynomiallyBounded sourceRows_polynomiallyBounded
    (source_wordLength_polynomiallyBounded (fun N => N^2) (fun _ => 256) sourceFamilyRadius
      sourceRows_polynomiallyBounded (polynomiallyBounded_const 256) sourceFamilyMagnitude_polynomiallyBounded)

end NuSeal.SourceProgramSerialization
