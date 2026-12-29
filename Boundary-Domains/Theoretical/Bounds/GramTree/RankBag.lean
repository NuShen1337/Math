import Statement.Bounds.GramTree.BagCompletion

/-! # Principal ranks bound every realization from below -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

variable {ι : Type} {s : ℕ → Finset ι} {M : ℕ → Matrix ι ι ℂ} {I : Finset ι}

theorem rank_bag (hd : d ∈ rows F s M n) : height s M n ≤ d := by
  obtain ⟨Z,_,hZ⟩ := hd
  apply Finset.sup_le
  intro j hj
  let B := Z.submatrix id (Subtype.val : s j → ι)
  have h : principal (s j) (M j) = Bᴴ*B := by
    ext a b
    exact (hZ j (Finset.mem_range.mp hj) a a.property b b.property).symm
  rw [h,Matrix.rank_conjTranspose_mul_self]
  simpa only [Fintype.card_fin] using B.rank_le_card_height

theorem rank_width {V : Type} (f : ι → V)
    (hk : ∀ j < n, ((s j).image f).card ≤ k+1)
    (hr : ∀ j < n, ∀ v ∈ (s j).image f, ((s j).filter fun i => f i = v).card ≤ r) :
    height s M n ≤ (k+1)*r := by
  apply Finset.sup_le
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hc : (s j).card ≤ ((s j).image f).card * r := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := (s j).image f)
      (fun i hi => Finset.mem_image_of_mem f hi)]
    simpa only [Finset.sum_const,smul_eq_mul] using Finset.sum_le_sum (hr j hj')
  exact (Matrix.rank_le_card_width _).trans (by
    rw [Fintype.card_coe]
    exact hc.trans (Nat.mul_le_mul_right r (hk j hj')))

end BoundaryDomains.Bounds.Bag
