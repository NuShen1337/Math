import Theoretical.Inverse.Spectra.OrderedError
import Statement.Inverse.Construction.ClockIndex

/-! # Spectral lists of the two sides of the clock equation -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Ordered
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d p q : ℕ} {x y a b c γ : ℝ} {A R H Y Z : Square d}

theorem twice_sorted (hy : Y.IsHermitian) :
    Monotone (twiceList (values hy)) ∧
    ∃ W : unitary (Square (d+d)), diagonalPair (Y,Y) = form W (twiceList (values hy)) := by
  refine ⟨fun i j hij => values_mono hy (show (⟨i.val / 2,by omega⟩ : Fin d) ≤
    ⟨j.val / 2,by omega⟩ from Nat.div_le_div_right hij),?_⟩
  apply pair_form _ (interleave d) _ _ (represent hy) (represent hy)
  · intro i
    apply congrArg (values hy)
    apply Fin.ext
    change (0 + 2*i.val)/2 = i.val
    omega
  · intro i
    apply congrArg (values hy)
    apply Fin.ext
    change (1 + 2*i.val)/2 = i.val
    omega

theorem ones_sorted (hz : 0 ≤ Z) (hz' : Z ≤ 1) (hf : Z.IsHermitian) :
    Monotone (fillOnes (values hf)) ∧
    ∃ W : unitary (Square (d+d)), diagonalPair ((1 : Square d),Z) =
      form W (fillOnes (values hf)) := by
  constructor
  · intro i j h
    unfold fillOnes
    split_ifs with hi hj
    · exact values_mono hf h
    · exact (value_window hz hz' _).2
    · omega
    · exact le_rfl
  · let e : Fin d ⊕ Fin d ≃ Fin (d+d) := (Equiv.sumComm _ _).trans finSumFinEquiv
    apply pair_form _ e _ _ (form_one hf.eigenvectorUnitary).symm (represent hf)
    · intro i
      have hs : (e (.inl i)).val = d+i.val := rfl
      rw [fillOnes,dite_eq_right (by omega)]
    · intro i
      have hs : (e (.inr i)).val = i.val := rfl
      rw [fillOnes,dite_eq_left (by omega)]
      rfl

theorem block_comparison (hy : Y.IsHermitian) (hz : 0 ≤ Z) (hz' : Z ≤ 1)
    (hf : Z.IsHermitian) (W : unitary (Square (d+d))) {t : ℝ}
    (h : ‖W.val * diagonalPair (Y,Y) * star W.val - diagonalPair ((1 : Square d),Z)‖ ≤ t)
    (i : Fin (d+d)) :
    twiceList (values hy) i ≤ fillOnes (values hf) i + t ∧
    fillOnes (values hf) i ≤ twiceList (values hy) i + t := by
  obtain ⟨hm,U,hU⟩ := twice_sorted hy
  obtain ⟨hn,V,hV⟩ := ones_sorted hz hz' hf
  exact compare_lists W hm hn hU hV h i

end BoundaryDomains.Clock
