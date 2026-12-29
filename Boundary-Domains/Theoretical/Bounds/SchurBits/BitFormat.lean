import Statement.Bounds.Schur.HeightData

/-! # Numerator and denominator estimates from the input array -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

theorem width_le_iff {q : ℚ} {L : ℕ} :
    width q ≤ L ↔ q.num.natAbs < 2^L ∧ q.den < 2^L := by
  rw [width,max_le_iff,Nat.size_le,Nat.size_le]

variable [Fintype V]

theorem input_width (M : Data V) (i j : V) :
    width (M.1 i j) ≤ inputBits M ∧ width (M.2 i j) ≤ inputBits M := by
  exact max_le_iff.mp (Finset.le_sup
    (f := fun p : V × V => max (width (M.1 p.1 p.2)) (width (M.2 p.1 p.2)))
      (Finset.mem_univ (i,j)))

theorem common_pos (M : Data V) : 0 < common M := by
  apply Finset.prod_pos
  intro e _
  exact Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)

theorem common_dvd (M : Data V) (i j : V) :
    (M.1 i j).den ∣ common M ∧ (M.2 i j).den ∣ common M := by
  have h : (M.1 i j).den * (M.2 i j).den ∣ common M :=
    Finset.dvd_prod_of_mem (f := fun e : V × V =>
      (M.1 e.1 e.2).den * (M.2 e.1 e.2).den) (mem_univ (i,j))
  exact ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩

theorem common_bound (M : Data V) :
    common M ≤ 2 ^ clearExp (Fintype.card V) (inputBits M) := by
  calc
    _ ≤ ∏ _ : V × V, 2 ^ (2 * inputBits M) := by
      refine prod_le_prod ?_
      intro p _
      obtain ⟨hr,hi⟩ := input_width M p.1 p.2
      rw [two_mul,pow_add]
      exact Nat.mul_le_mul (width_le_iff.mp hr).2.le (width_le_iff.mp hi).2.le
    _ = _ := by rw [prod_const,card_univ,Fintype.card_prod,← pow_mul,clearExp]

end BoundaryDomains.Bounds.Schur
