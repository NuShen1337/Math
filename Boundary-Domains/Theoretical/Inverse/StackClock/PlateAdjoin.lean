import Theoretical.Inverse.StackClock.PairFacts
import Theoretical.Inverse.LayerPrice.ChargeTrace

/-! # Combining a pair of traces with one commutator -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem qpay (ha : CanPay F A) (hb : CanPay F B) : CanPay F (diagonalPair (A,B)) := by
  obtain ⟨P,M,N,h⟩ := ha
  obtain ⟨Q,S,T,g⟩ := hb
  refine ⟨diagonalPair (P,Q),diagonalPair (M,S),diagonalPair (N,T),
    diagonalPair_proj h.proj g.proj,quad_field h.field (Entries.zero _) (Entries.zero _) g.field,
    h.first.pair g.first,h.second.pair g.second,?_⟩
  rw [pair_minus,pair_times,pair_times,pair_minus,h.exactCost,g.exactCost]

theorem pair_missing (A B C E : Square d) :
    missing (diagonalPair (A,B)) (diagonalPair (C,E)) =
      diagonalPair (missing A C,missing B E) := by
  unfold missing
  rw [← pair_one d d,pair_minus,pair_times,pair_star,pair_times]

theorem component_pay (c : ℂ) (h : CanPay F (missing (c • (1:Square d)) X)) (n : ℕ) :
    CanPay F (missing (c • (1:Square (size d n))) (copies X n)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [copies,← pair_one (size d n) (size d n),pair_smul,pair_missing]
    exact qpay ih ih

theorem stack_pay {q : ℚ} (p : ℚ) {f : ℕ → Square d}
    (h : ∀ t < n, CanPay F (missing (((q*p^t:ℚ):ℂ) • (1:Square d)) (f t))) :
    CanPay F (missing ((q:ℂ) • (stack p d n).H) (levels f n)) := by
  induction n generalizing q f with
  | zero =>
    have hz : (stack p d 0).H = 0 := rfl
    rw [missing,hz,smul_zero,Matrix.zero_mul,Matrix.mul_zero]
    exact pay_zero _ _
  | succ n ih =>
    have hh := h 0 (by omega)
    rw [pow_zero,mul_one] at hh
    rw [stack,attach,levels,pair_smul,pair_missing,smul_smul,← Rat.cast_mul]
    apply qpay (component_pay _ hh _)
    apply ih
    intro t ht
    rw [mul_assoc,← pow_succ']
    exact h _ (by omega)

end BoundaryDomains.Controller
