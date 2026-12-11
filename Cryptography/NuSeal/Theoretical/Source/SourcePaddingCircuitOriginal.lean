import Theoretical.Source.SourcePaddingCircuit

/-!
# Concrete padded compiler at the original generated parameters

The finite matrix family has exactly `N^2` rows and `N^2` columns.  Its actual
source and unrestricted-point descriptors use one public capacity, instantiated
at the original generated radius and scale.  The bounds below depend only on
`N`: no radius, logarithm, hash tape, mask, or source instance remains in them.
-/
set_option maxHeartbeats 2000000
namespace NuSeal.SourcePaddingCircuit
open SourceEncoding UniversalNand

abbrev originalInstance (N : Nat) := Instance (N ^ 2) (N ^ 2)

noncomputable def originalLength (N : Nat) (hN : 16 ≤ N) : Nat :=
  SourceEncoding.bitLength (N ^ 2) 256 (generatedSourceParameters N hN).radius

noncomputable def originalCapacity (N : Nat) (hN : 16 ≤ N) : Nat :=
  capacity (N ^ 2) 256 (N ^ 2) (generatedSourceParameters N hN).radius

noncomputable def originalVerify (N : Nat) (hN : 16 ≤ N) :
    originalInstance N → BinaryWord (originalLength N hN) → Bool :=
  verify (r := N ^ 2) (d := 256) (t := N ^ 2)
    (generatedSourceParameters N hN).radius (generatedSourceParameters N hN).scale

abbrev originalExecutable (N : Nat) (hN : 16 ≤ N) :=
  Code (originalLength N hN + 2) (originalCapacity N hN)

/-- The generic compiler is fully instantiated; there are no compiler fields
or semantic/size obligations left to the original-family caller. -/
noncomputable def originalCompiler (N : Nat) (hN : 16 ≤ N) :
    SourcePaddedCompiler (originalVerify N hN) (originalExecutable N hN)
      (originalCapacity N hN) :=
  compiler (r := N ^ 2) (d := 256) (t := N ^ 2)
    (generatedSourceParameters N hN).radius (generatedSourceParameters N hN).scale

noncomputable def originalDescriptorLength (N : Nat) (hN : 16 ≤ N) : Nat :=
  descriptorLength (N ^ 2) 256 (N ^ 2) (generatedSourceParameters N hN).radius

/-- An explicit degree-three polynomial in the original security parameter. -/
def originalLengthPolynomial (N : Nat) : Nat := 768 * N ^ 3 + 512 * N ^ 2

/-- An explicit degree-six polynomial bounding the number of actual gates. -/
def originalCapacityPolynomial (N : Nat) : Nat :=
  9718784 * N ^ 6 + 6414336 * N ^ 5 + 11158784 * N ^ 4 +
    338688 * N ^ 3 + 188692 * N ^ 2 + 120 * N + 94

/-- An explicit degree-twelve polynomial bounding serialized descriptor bits. -/
def originalDescriptorPolynomial (N : Nat) : Nat :=
  (2 * originalCapacityPolynomial N + 1) *
    (originalLengthPolynomial N + 2 + originalCapacityPolynomial N)

theorem magnitudeWidth_le_radius_add_one (B : Nat) : magnitudeWidth B ≤ B + 1 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  exact Nat.le_of_lt (Nat.lt_two_pow_self)

/-- A deliberately coarse linear bound removes the generated logarithm. -/
theorem original_magnitudeWidth_le (N : Nat) (hN : 16 ≤ N) :
    magnitudeWidth (generatedSourceParameters N hN).radius ≤ 3 * N + 1 := by
  have hw := generated_magnitudeWidth_bound N hN
  have hc : Nat.clog 2 N ≤ N := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    exact Nat.le_of_lt (Nat.lt_two_pow_self)
  dsimp only at hw
  omega

theorem originalLength_le_polynomial (N : Nat) (hN : 16 ≤ N) :
    originalLength N hN ≤ originalLengthPolynomial N := by
  have hb := original_magnitudeWidth_le N hN
  unfold originalLength SourceEncoding.bitLength originalLengthPolynomial
  calc
    N ^ 2 * 256 * (magnitudeWidth (generatedSourceParameters N hN).radius + 1) ≤
        N ^ 2 * 256 * (3 * N + 1 + 1) := by gcongr
    _ = 768 * N ^ 3 + 512 * N ^ 2 := by ring

theorem originalCapacity_le_polynomial (N : Nat) (hN : 16 ≤ N) :
    originalCapacity N hN ≤ originalCapacityPolynomial N := by
  have hb := original_magnitudeWidth_le N hN
  unfold originalCapacity
  rw [capacity_polynomial]
  calc
    _ ≤ (N ^ 2)*256*(40*(3*N+1)+7) +
      (N ^ 2)*256*(4*((N ^ 2+1)*(2*(3*N+1)+3+19*(2*(3*N+1)+(N ^ 2)*256+N ^ 2+2))+1) +
        40*(2*(3*N+1)+(N ^ 2)*256+N ^ 2+2)+4) +
      (N ^ 2)*256*(21*(3*N+1)*(2*(3*N+1)+1)+3+
        19*(2*(3*N+1)+(N ^ 2)*256+N ^ 2+2)) +
      20*(2*(3*N+1)+(N ^ 2)*256+N ^ 2+2)+6 +
      4*(((N ^ 2)*256)*((3*N+1)+1)) +
      2*(((N ^ 2)*256)*((3*N+1)+1)+1)*(4*(((N ^ 2)*256)*((3*N+1)+1))+3)+2 := by
        gcongr
    _ = originalCapacityPolynomial N := by unfold originalCapacityPolynomial; ring

/-- The polynomial bounds the actual serialization of either compiler branch. -/
theorem originalDescriptorLength_le_polynomial (N : Nat) (hN : 16 ≤ N) :
    originalDescriptorLength N hN ≤ originalDescriptorPolynomial N := by
  have hc := originalCapacity_le_polynomial N hN
  have hl := originalLength_le_polynomial N hN
  unfold originalDescriptorLength
  rw [descriptorLength_polynomial]
  change (2 * originalCapacity N hN + 1) *
    (originalLength N hN + 2 + originalCapacity N hN) ≤ _
  unfold originalDescriptorPolynomial
  gcongr

@[simp] theorem originalCompiler_correct (N : Nat) (hN : 16 ≤ N)
    (p : SourceProgram (originalInstance N) (originalLength N hN)) :
    (originalCompiler N hN).run ((originalCompiler N hN).compile p) =
      p.eval (originalVerify N hN) := (originalCompiler N hN).correct p

@[simp] theorem originalCompiler_padded (N : Nat) (hN : 16 ≤ N)
    (p : SourceProgram (originalInstance N) (originalLength N hN)) :
    (originalCompiler N hN).size ((originalCompiler N hN).compile p) =
      originalCapacity N hN := (originalCompiler N hN).padded p

/-- In particular the compiled program's measured size is polynomial in N. -/
theorem originalCompiler_size_le_polynomial (N : Nat) (hN : 16 ≤ N)
    (p : SourceProgram (originalInstance N) (originalLength N hN)) :
    (originalCompiler N hN).size ((originalCompiler N hN).compile p) ≤
      originalCapacityPolynomial N := by
  rw [originalCompiler_padded]
  exact originalCapacity_le_polynomial N hN

/-- A compact monomial envelope for the raw input length. -/
theorem originalLength_le_monomial (N : Nat) (hN : 16 ≤ N) :
    originalLength N hN ≤ 1280 * (N + 1) ^ 3 := by
  have hp (k : Nat) (hk : k ≤ 3) : N ^ k ≤ (N + 1) ^ 3 :=
    (Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) hk)
  have hl := originalLength_le_polynomial N hN
  unfold originalLengthPolynomial at hl
  have h2 := hp 2 (by decide)
  have h3 := hp 3 (by decide)
  omega

/-- A compact degree-six gate bound depending only on N. -/
theorem originalCapacity_le_monomial (N : Nat) (hN : 16 ≤ N) :
    originalCapacity N hN ≤ 28000000 * (N + 1) ^ 6 := by
  have hp (k : Nat) (hk : k ≤ 6) : N ^ k ≤ (N + 1) ^ 6 :=
    (Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) hk)
  have hc := originalCapacity_le_polynomial N hN
  unfold originalCapacityPolynomial at hc
  have h0 := hp 0 (by decide)
  have h1 := hp 1 (by decide)
  have h2 := hp 2 (by decide)
  have h3 := hp 3 (by decide)
  have h4 := hp 4 (by decide)
  have h5 := hp 5 (by decide)
  have h6 := hp 6 (by decide)
  simp only [pow_zero, pow_one] at h0 h1
  omega

/-- A compact degree-twelve bound for all actual source/point descriptors. -/
theorem originalDescriptorLength_le_monomial (N : Nat) (hN : 16 ≤ N) :
    originalDescriptorLength N hN ≤ 2000000000000000 * (N + 1) ^ 12 := by
  have hc := originalCapacity_le_monomial N hN
  have hl := originalLength_le_monomial N hN
  have h36 : (N + 1) ^ 3 ≤ (N + 1) ^ 6 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have hl6 : originalLength N hN ≤ 1280 * (N + 1) ^ 6 :=
    hl.trans (Nat.mul_le_mul_left 1280 h36)
  have hq : 1 ≤ (N + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hleft : 2 * originalCapacity N hN + 1 ≤ 56000001 * (N + 1) ^ 6 := by omega
  have hright : originalLength N hN + 2 + originalCapacity N hN ≤
      28001282 * (N + 1) ^ 6 := by omega
  unfold originalDescriptorLength
  rw [descriptorLength_polynomial]
  change (2 * originalCapacity N hN + 1) *
    (originalLength N hN + 2 + originalCapacity N hN) ≤ _
  calc
    _ ≤ (56000001 * (N + 1) ^ 6) * (28001282 * (N + 1) ^ 6) :=
      Nat.mul_le_mul hleft hright
    _ = 1568071820001282 * (N + 1) ^ 12 := by ring
    _ ≤ 2000000000000000 * (N + 1) ^ 12 := by gcongr; norm_num

/-- Serialized descriptor of the actual original-family compiled program. -/
noncomputable def originalDescription (N : Nat) (hN : 16 ≤ N)
    (p : SourceProgram (originalInstance N) (originalLength N hN)) :
    Fin (originalDescriptorLength N hN) → Bool :=
  description (r := N ^ 2) (d := 256) (t := N ^ 2)
    (generatedSourceParameters N hN).radius (generatedSourceParameters N hN).scale p

/-- One fixed universal graph executes both original-family branches, with
constant pins supplied internally from the unrestricted raw word. -/
theorem originalDescription_eval (N : Nat) (hN : 16 ≤ N)
    (p : SourceProgram (originalInstance N) (originalLength N hN))
    (u : BinaryWord (originalLength N hN)) :
    (UniversalNand.graph (originalLength N hN + 2) (originalCapacity N hN)).eval
      (originalDescription N hN p) (rawInputs (fun i => bitToBool (u i))) =
      p.eval (originalVerify N hN) u :=
  description_eval (r := N ^ 2) (d := 256) (t := N ^ 2)
    (generatedSourceParameters N hN).radius (generatedSourceParameters N hN).scale p u

end NuSeal.SourcePaddingCircuit
