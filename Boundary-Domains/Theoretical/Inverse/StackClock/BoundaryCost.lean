import Theoretical.Inverse.StackClock.PackedSequence

/-! # At most two base blocks contribute errors at an unfinished step -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem count_le_size (X : Square d) (s : ℝ) : badCount X s ≤ d :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem levels_error (e : Expr V) (f : ℕ → Table V d) (n : ℕ)
    (hs : 0 ≤ s) (h : ∀ i, i+1<n → ‖value (f i) e‖ ≤ s) :
    badCount (value (fun j => levels (fun i => f i j) n) e) s ≤ 2*d := by
  induction n generalizing f with
  | zero =>
    exact (count_le_size _ _).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  | succ n ih =>
    cases n with
    | zero =>
      exact (count_le_size _ _).trans_eq (by rw [size_eq,pow_one])
    | succ n =>
      have he (a b : Table V (size d (n+1))) :
          value (fun i => diagonalPair (a i,b i)) e = diagonalPair (value a e,value b e) := by
        simp only [matrix_value,pair_eval]
      change badCount (value (fun j => diagonalPair
        (copies (f 0 j) (n+1),levels (fun t => f (t+1) j) (n+1))) e) s ≤ _
      rw [he (fun i => copies (f 0 i) (n+1)) (fun j => levels (fun t => f (t+1) j) (n+1)),
        pair_count _ _ hs,copies_eval,copies_count _ hs,badCount_zero (h 0 (by omega)),
        mul_zero,zero_add]
      exact ih (fun i => f (i+1)) (fun i hi => h _ (by omega))

end BoundaryDomains.Controller
