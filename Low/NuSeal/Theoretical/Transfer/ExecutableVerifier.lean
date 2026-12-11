import Theoretical.Transfer.RingEncoding
import Theoretical.Transfer.ParameterGenerator

namespace NuSeal

/-- Exact integer implementation of the original coefficient verifier.
This is a total Boolean computation, including malformed parameter values;
security statements separately impose the intended parameter conditions. -/
def verifyOriginal {r t z : Nat} (q B F : Int)
    (S : Fin t → Fin r → Int) (rhs : Fin t → Int)
    (x y : Fin r → Int) (filler : Fin z → Int) : Bool := by
  letI : Decidable (OriginalRelation q B F S rhs x y filler) := by
    unfold OriginalRelation
    infer_instance
  exact decide (OriginalRelation q B F S rhs x y filler)

theorem verifyOriginal_iff {r t z : Nat} (q B F : Int)
    (S : Fin t → Fin r → Int) (rhs : Fin t → Int)
    (x y : Fin r → Int) (filler : Fin z → Int) :
    verifyOriginal q B F S rhs x y filler = true ↔
      OriginalRelation q B F S rhs x y filler := by
  simp [verifyOriginal]

theorem verifyOriginal_complete {r t z : Nat} (q B F : Int)
    (S : Fin t → Fin r → Int) (rhs : Fin t → Int) (y : Fin r → Int)
    (h : CoreRelation B F S rhs y) :
    verifyOriginal q B F S rhs (fun i => F * y i) y (fun _ : Fin z => 0) = true := by
  exact (verifyOriginal_iff _ _ _ _ _ _ _ _).mpr (core_to_original _ _ _ _ _ _ h)

namespace RingEncoding

/-- All-coefficient implementation of the original quotient-ring verifier.
The use of integer congruences and the full integer norm makes this executable;
the theorem below proves its agreement with actual quotient-ring equations. -/
def verifyCoefficientOriginal {d r t z : Nat} (q B F : Int)
    (S : Fin t → Fin r → Int)
    (x y : Fin r → Fin d → Int) (filler : Fin z → Fin d → Int) : Bool := by
  letI : Decidable (CoefficientOriginalRelation q B F S x y filler) := by
    unfold CoefficientOriginalRelation
    infer_instance
  exact decide (CoefficientOriginalRelation q B F S x y filler)

theorem verifyCoefficientOriginal_iff {d r t z : Nat} (q B F : Int)
    (S : Fin t → Fin r → Int)
    (x y : Fin r → Fin d → Int) (filler : Fin z → Fin d → Int) :
    verifyCoefficientOriginal q B F S x y filler = true ↔
      CoefficientOriginalRelation q B F S x y filler := by
  simp [verifyCoefficientOriginal]

theorem verifyCoefficientOriginal_iff_ring {q d r t z : Nat} [Fact (1 < q)]
    (hd : 0 < d) (B F : Int) (S : Fin t → Fin r → Int)
    (x y : Fin r → Fin d → Int) (filler : Fin z → Fin d → Int) :
    verifyCoefficientOriginal (q : Int) B F S x y filler = true ↔
      MatrixOriginalRelation (q := q) hd B F S x y filler := by
  rw [verifyCoefficientOriginal_iff, matrix_original_iff_ring,
    ring_original_iff_coefficients]

theorem verifyCoefficientOriginal_complete {d r t z : Nat} (q B F : Int)
    (S : Fin t → Fin r → Int) (y : Fin r → Fin d → Int)
    (h : CoefficientCoreRelation B F S y) :
    verifyCoefficientOriginal q B F S (fun i k => F * y i k) y
      (fun _ : Fin z => fun _ => 0) = true := by
  exact (verifyCoefficientOriginal_iff _ _ _ _ _ _ _).mpr
    (coefficient_core_to_original _ _ _ _ _ h)

/-- Exact original generator through the executable all-coefficient verifier
to the same-radius core. The minimum-prime and multiplicative-order bounds
are proved upstream; no caller-supplied modulus/order/budget bound remains. -/
theorem generated_source_verifier_core_equivalence
    (N : Nat) (hN : 16 ≤ N) {d r t z : Nat}
    (S : Fin t → Fin r → Int) (y : Fin r → Fin d → Int)
    (hr : r ≤ 512 * N ^ 2) (hS : BinaryMatrix S) :
    let p := generatedSourceParameters N hN
    (∃ x : Fin r → Fin d → Int, ∃ w : Fin z → Fin d → Int,
      verifyCoefficientOriginal p.q p.radius p.scale S x y w = true) ↔
      CoefficientCoreRelation p.radius p.scale S y := by
  dsimp only
  simp_rw [verifyCoefficientOriginal_iff]
  have hnowrap := generated_source_nonwrap N hN r hr
  constructor
  · rintro ⟨x, w, hw⟩
    exact coefficient_original_to_core _ _ _ S x y w hnowrap.1
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) hS hnowrap.2.1 hnowrap.2.2 hw
  · intro hy
    exact ⟨(fun i k => (generatedSourceParameters N hN).scale * y i k),
      (fun _ _ => 0), coefficient_core_to_original _ _ _ S y hy⟩

end RingEncoding
end NuSeal
