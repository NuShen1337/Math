import Theoretical.Inverse.CommonKernel.AxisCoordinates

/-! # Decoding a unitary between two equally sized axes -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

variable [Fintype J] (C : Columns L D d)

theorem Columns.decode (i j : Location L) {A : Square D}
    (ha : Between (C.axis i) (C.axis j) A) :
    let B := (C.col j)ᴴ * A * C.col i
    B ∈ unitary (Square d) ∧ C.bridge i j B = A := by
  let B := (C.col j)ᴴ * A * C.col i
  have he : C.col j * B = A * C.col i := by
    unfold B
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← axis,ha.tgt]
  have hv : Bᴴ * B = 1 := by
    have hs : Aᴴ*A = C.axis i := ha.left
    change ((C.col j)ᴴ * A * C.col i)ᴴ * B = 1
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      Matrix.mul_assoc,he,← Matrix.mul_assoc Aᴴ,hs,axis,Matrix.mul_assoc (C.col i),
      norm,Matrix.mul_one,norm]
  refine ⟨⟨hv,mul_eq_one_comm.mp hv⟩,?_⟩
  change C.col j * B * (C.col i)ᴴ = _
  rw [he,Matrix.mul_assoc,← axis,ha.src]

theorem Columns.decode_main (S : Wiring L) {M : Wire L → Square D}
    (hM : S.design.frame.Maps C.axis M) :
    Feasible .complex (C.extract M) ∧
      ∀ i, M (primary L (some i)) = C.reader (C.extract M) (primary L (some i)) := by
  have h (i : V) := hM.move (primary L (some i))
  simp only [S.source,S.target,primary,src,dst] at h
  have h₁ (i : V) := C.decode _ _ (h i)
  exact ⟨fun i => ⟨(h₁ i).1,fun _ _ => trivial⟩,fun i => (h₁ i).2.symm⟩

end BoundaryDomains.Common
