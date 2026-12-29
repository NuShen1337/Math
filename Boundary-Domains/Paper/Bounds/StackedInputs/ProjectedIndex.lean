import Paper.Bounds.StackedInputs.SharedLattice
import Theoretical.Bounds.StackedInputs.Fifths
import Theoretical.Bounds.StackedInputs.WeightedColumns

/-! # A fixed denominator with arbitrarily many independent congruences -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix
open scoped Classical

variable {d p r : ℕ}

theorem repeated_projection {a b : Fin r → Fin d} (hr : 0 < r) (ha : Function.Injective a)
    (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j) :
    let P := paired a b
    Pᵀ = P ∧ P*P = P ∧ P.rank = r ∧ P.den = 5 ∧
      (@inputs d P 5 ⟨by decide⟩).index = 5^r ∧ @length d P 5 ⟨by decide⟩ = r := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let U := columns a b
  let N := U * Uᵀ
  let P := fifths N
  have hn : N*N = (5:ℤ) • N := by
    change U * Uᵀ * (U * Uᵀ) = (5:ℤ) • (U * Uᵀ)
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ,paired_inner ha hb hab,
      Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]
  have he : N (a ⟨0,hr⟩) (a ⟨0,hr⟩) = 1 := leading_entry ha hab _
  have hx : P.den = 5 := fifth_den he
  have hs : (pick a)ᵀ * U = 1 := first_split ha hab
  let D : Factors P.num r := {
    left := U
    right := Uᵀ
    read := (pick a)ᵀ
    put := pick a
    pivot := fun _ => 1
    nonzero := fun _ => one_ne_zero
    left_inv := hs
    right_inv := by simpa using congrArg Matrix.transpose hs
    recover := by
      rw [diagonal_one,Matrix.mul_one]
      exact (fifth_num he).symm }
  have hl : length P 5 = r := by
    rw [index_log D]
    have hd : (5:ℕ).factorization 5 = 1 := Nat.Prime.factorization_self (by decide)
    simp [poleSum,pole,D,hx,hd]
  have hi : (inputs P 5).index = 5^r := (index_power P 5).trans (by rw [hl])
  have ht := fifth_projection (show Nᵀ = N by simp [N]) hn
  exact ⟨ht.1,ht.2,(factor_count D).symm,hx,hi,hl⟩

theorem projected_index (hr : 0 < r) (hd : 2*r ≤ d) :
    ∃ P : Block ℚ d d, Pᵀ = P ∧ P*P = P ∧ P.rank = r ∧ P.den = 5 ∧
      (@inputs d P 5 ⟨by decide⟩).index = 5^r ∧ @length d P 5 ⟨by decide⟩ = r := by
  let a : Fin r → Fin d := fun i => ⟨2*i.val,by omega⟩
  let b : Fin r → Fin d := fun i => ⟨2*i.val+1,by omega⟩
  refine ⟨paired a b,repeated_projection hr ?_ ?_ ?_⟩
  · intro i j h
    have eq : 2*i.val = 2*j.val := congrArg Fin.val h
    omega
  · intro i j h
    have eq : 2*i.val+1 = 2*j.val+1 := congrArg Fin.val h
    omega
  · intro i j h
    have eq : 2*i.val = 2*j.val+1 := congrArg Fin.val h
    omega

end BoundaryDomains.Bounds.LocalIndex
