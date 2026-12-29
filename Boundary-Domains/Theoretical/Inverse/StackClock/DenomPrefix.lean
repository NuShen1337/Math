import Theoretical.Inverse.StackClock.PrefixPay
import Theoretical.Inverse.StackClock.PlateAdjoin

/-! # Clearing all the finitely many rational denominators at once -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem clear_prefix (p : ℚ) (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ∀ t < n, ∃ m : ℕ, (k:ℚ)*(p^t)^2=m := by
  induction n with
  | zero => exact ⟨1,one_pos,fun i h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨k,hk,h⟩ := ih
    let q := (p^n)^2
    refine ⟨k*q.den,Nat.mul_pos hk q.den_pos,fun t ht => ?_⟩
    by_cases he : t=n
    · subst t
      refine ⟨k*q.num.toNat,?_⟩
      have hn : 0 ≤ q.num := Rat.num_nonneg.mpr (sq_nonneg _)
      rw [Nat.cast_mul,Nat.cast_mul,mul_assoc]
      congr 1
      change (q.den:ℚ)*q=(q.num.toNat:ℚ)
      rw [Rat.den_mul_eq_num,← Int.cast_natCast,Int.toNat_of_nonneg hn]
    obtain ⟨m,hm⟩ := h t (by omega)
    refine ⟨q.den*m,?_⟩
    rw [Nat.cast_mul,Nat.cast_mul,← hm]
    ring

theorem Window.clear {Z' : ℕ → Table V d} (h : Window F M u n s r Z')
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ CanPay F (missing (stack p (d*k) n).H
      (levels (fun t => amplify k (Z' t M.pay)) n)) := by
  obtain ⟨k,hk,ha⟩ := clear_prefix p n
  let : NeZero k := ⟨hk.ne'⟩
  refine ⟨k,hk,?_⟩
  have hh := stack_pay (q:=1) p (n:=n) (F:=F) (f:=fun t => amplify k (Z' t M.pay))
  simp only [one_mul,Rat.cast_one,one_smul] at hh
  apply hh
  exact fun t ht => layer_price (h.proj t ht) (h.boxes t ht _).field (pow_nonneg hp _)
    (pow_le_one₀ hp hp') (ha t ht)

end BoundaryDomains.Controller
