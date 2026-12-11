import Theoretical.Circuits.NandBitVector

/-!
# Polynomial cost bound for the original NAND bundling operation

The complete NuSeal closure already defines `Circuit.bundle` and proves its
exact evaluation and gate-count laws in `NandBitVector`. Reusing that actual
operation prevents duplicate declarations when the FP compiler and native
cryptographic endpoints are imported together.
-/
namespace NuSeal.NandArithmetic

/-- A uniform member bound gives the expected output-count times cost bound. -/
theorem Circuit.gates_bundle_le {n m B : Nat} (c : Fin m → Circuit n 1)
    (h : ∀ i, (c i).gates ≤ B) : (bundle c).gates ≤ m * B := by
  rw [gates_bundle]
  calc
    ∑ i, (c i).gates ≤ ∑ _ : Fin m, B := Finset.sum_le_sum (fun i _ => h i)
    _ = m * B := by simp

end NuSeal.NandArithmetic
