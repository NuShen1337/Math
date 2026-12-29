import Theoretical.Bounds.SchurResidual.ResidualBits
import Paper.Bounds.SchurArithmetic.CertifiedElimination
import Paper.Bounds.SchurResidual.SchurResidual

/-! # Edge correctness with a polynomial in order and integer input lengths -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix FiniteTest Finset
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
variable {d b p q n : ℕ} {U V : IntBlock d}

theorem edge_certificate (hb : 0 < b) (hq : 0 < q)
    (hu : ∀ i j, |(U i j).re| ≤ (b:ℤ) ∧ |(U i j).im| ≤ (b:ℤ))
    (hv : ∀ i j, |(V i j).re| ≤ (b:ℤ) ∧ |(V i j).im| ≤ (b:ℤ)) :
    let M := present (FiniteTest.residual ((q:GaussianInt) • (U*V)) (p*b*b))
    let L := residualBits d (scaleBits b p q)
    (edgeCheck b p q U V = true ↔ ‖unpack b U * unpack b V‖ ≤ (p:ℝ)/q) ∧
    (edgeCheck b p q U V = false → ∃ x : Fin d → ℂ,
      (∀ i, Coeff.gaussian.admits (x i)) ∧ quad (pack M) x < 0) ∧
    ∀ xs : List (Fin d), inputBits (sweep M xs) ≤ stateBits d L ∧
      ∀ k i j, ∀ t ∈ work (sweep M xs) k i j,
        Fits t (workBits d L) ∧ width t.value ≤ workBits d L := by
  have he := edge_bits p q hu hv
  have hs := certified_inspect
    (present_hermitian ((q:GaussianInt) • (U*V)) (p*b*b)) (order := List.finRange d) (by simp)
  rw [Fintype.card_fin] at hs
  refine ⟨edge_correct U V hb hq,hs.2.1,fun xs => ?_⟩
  obtain ⟨hm,hw⟩ := (hs.2.2 xs).2
  refine ⟨hm.trans (state_mono he),fun k i j t ht => ?_⟩
  obtain ⟨hf,hr⟩ := hw k i j t ht
  exact ⟨fits_mono hf (work_mono he),hr.trans (work_mono he)⟩

end BoundaryDomains.Bounds.Schur
