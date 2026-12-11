import Theoretical.Source.SourceProgramSerializationPointRaw

/-!
# Exact ordinary-bit generation of the existing padded point endpoint

This is literal Descriptor equality with SourcePaddingCircuit.code and hence
with originalCompiler.  No substitute point circuit or iO hybrid is introduced.
The same public capacity as the original source branch is retained.
-/
namespace NuSeal.SourceProgramSerialization
open NandArithmetic UniversalNand SourceEncoding

/-- The descriptor emitted by the bit circuit is exactly the existing code. -/
theorem pointDescriptor_eq_code {r d t : Nat} (B F : Nat)
    (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    pointDescriptor (SourceEncoding.bitLength r d B) (SourcePaddingCircuit.capacity r d t B) x =
      (SourcePaddingCircuit.code B F (.point (fun i => boolToBit (x i)))).serialize := by
  apply Descriptor.ext
  · funext j wire
    rw [← rawEdgeSelect_code_left, source_code_edges]
    change pointPaddedSelector x false j.val wire.val =
      rawEdgeSelect (edges (SourcePaddingCircuit.pointCircuit (fun i => boolToBit (x i))).program ++
        List.replicate (SourcePaddingCircuit.capacity r d t B -
          (SourcePaddingCircuit.pointCircuit (fun i => boolToBit (x i))).gates)
        (((SourcePaddingCircuit.pointCircuit (fun i => boolToBit (x i))).output 0).val,
         ((SourcePaddingCircuit.pointCircuit (fun i => boolToBit (x i))).output 0).val)) false j.val wire.val
    rw [rawEdgeSelect_pad]
    · rw [pointCircuit_activeSelector, edges_length]
      have hg : (SourcePaddingCircuit.pointCircuit (fun i => boolToBit (x i))).program.gates =
          2 * SourceEncoding.bitLength r d B + falseBefore x (SourceEncoding.bitLength r d B) :=
        pointCircuit_gateCount_falseBefore x
      rw [hg, pointCircuit_outputAddress]
      rfl
    · rw [edges_length]
      have h := SourcePaddingCircuit.programCircuit_gates_le (r := r) (d := d) (t := t) B F
        (.point (fun i => boolToBit (x i)))
      change (SourcePaddingCircuit.pointCircuit (fun i => boolToBit (x i))).gates ≤ _ at h
      have hj := j.isLt
      unfold Circuit.gates at *
      omega
  · funext j wire
    rw [← rawEdgeSelect_code_right, source_code_edges]
    change pointPaddedSelector x true j.val wire.val =
      rawEdgeSelect (edges (SourcePaddingCircuit.pointCircuit (fun i => boolToBit (x i))).program ++
        List.replicate (SourcePaddingCircuit.capacity r d t B -
          (SourcePaddingCircuit.pointCircuit (fun i => boolToBit (x i))).gates)
        (((SourcePaddingCircuit.pointCircuit (fun i => boolToBit (x i))).output 0).val,
         ((SourcePaddingCircuit.pointCircuit (fun i => boolToBit (x i))).output 0).val)) true j.val wire.val
    rw [rawEdgeSelect_pad]
    · rw [pointCircuit_activeSelector, edges_length]
      have hg : (SourcePaddingCircuit.pointCircuit (fun i => boolToBit (x i))).program.gates =
          2 * SourceEncoding.bitLength r d B + falseBefore x (SourceEncoding.bitLength r d B) :=
        pointCircuit_gateCount_falseBefore x
      rw [hg, pointCircuit_outputAddress]
      rfl
    · rw [edges_length]
      have h := SourcePaddingCircuit.programCircuit_gates_le (r := r) (d := d) (t := t) B F
        (.point (fun i => boolToBit (x i)))
      change (SourcePaddingCircuit.pointCircuit (fun i => boolToBit (x i))).gates ≤ _ at h
      have hj := j.isLt
      unfold Circuit.gates at *
      omega
  · funext wire
    rw [serialize_output_val, source_code_output]
    change decide (wire.val = pointOutputAddress _ (falseBefore x _)) =
      decide (wire.val = ((SourcePaddingCircuit.pointCircuit (fun i => boolToBit (x i))).output 0).val)
    rw [pointCircuit_outputAddress]

/-- Exact serialized endpoint equality, not merely equality of evaluations. -/
theorem pointGenerator_description {r d t : Nat} (B F : Nat)
    (seed : Fin (SourceEncoding.bitLength r d B)) (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (pointGenerator (SourceEncoding.bitLength r d B) (SourcePaddingCircuit.capacity r d t B) seed).eval x =
      SourcePaddingCircuit.description B F (.point (fun i => boolToBit (x i))) := by
  rw [pointGenerator_eval, pointDescriptor_eq_code (t := t) B F]
  rfl

/-- Direct equality to the original public-N source/point compiler serialization. -/
theorem pointGenerator_originalDescription (N : Nat) (hN : 16 ≤ N)
    (seed : Fin (SourcePaddingCircuit.originalLength N hN))
    (x : Fin (SourcePaddingCircuit.originalLength N hN) → Bool) :
    (pointGenerator (SourcePaddingCircuit.originalLength N hN)
      (SourcePaddingCircuit.originalCapacity N hN) seed).eval x =
      SourcePaddingCircuit.originalDescription N hN (.point (fun i => boolToBit (x i))) :=
  pointGenerator_description (r := N^2) (d := 256) (t := N^2)
    (generatedSourceParameters N hN).radius (generatedSourceParameters N hN).scale seed x

end NuSeal.SourceProgramSerialization
