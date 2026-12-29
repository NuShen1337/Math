import Statement.Foundations.FiniteTestRational.RationalOrder

/-! # Finite search bounds for signed arrays -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem numeral_all (m : ℕ) (hm : 0 < m)
    (n : ℕ) (f : Fin n → ℕ) (h : ∀ i, f i < m) :
    ∃ c, c < m^n ∧ ∀ i : Fin n, numeral m c i = f i := by
  induction n with
  | zero => exact ⟨0,by simp,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨c,hc,he⟩ := ih (fun i => f i.succ) (fun i => h _)
    have h₀ := h 0
    refine ⟨f 0 + m*c,?_,?_⟩
    · rw [pow_succ']
      exact (Nat.add_lt_add_right h₀ _).trans_le
        (by simpa only [Nat.mul_succ,add_comm] using Nat.mul_le_mul_left m hc)
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [numeral,Nat.mod_eq_of_lt h₀]
      · rw [numeral,Fin.val_succ,pow_succ',← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt h₀,zero_add]
        exact he j

theorem signed_array (b : ℕ) (f : Fin n → ℤ) (h : ∀ i, |f i| ≤ (b:ℤ)) :
    ∃ c, c < (2*b+1)^n ∧ ∀ i : Fin n, signedDigit b c i = f i := by
  let g (i : Fin n) := (f i + b).toNat
  have hg (i : Fin n) : g i < 2*b+1 := by
    obtain ⟨_,_⟩ := abs_le.mp (h i)
    dsimp [g]
    omega
  obtain ⟨c,hc,he⟩ := numeral_all (2*b+1) (by omega) n g hg
  refine ⟨c,hc,fun i => ?_⟩
  obtain ⟨_,_⟩ := abs_le.mp (h i)
  rw [signedDigit,he]
  dsimp [g]
  omega

end BoundaryDomains.FiniteTest
