import Theoretical.Inverse.Orders.BlockCounts
import Theoretical.Inverse.Division.CycleTuple
import Theoretical.Inverse.Orders.RationalMix

/-! # Repetition and padding of a polynomial program -/

noncomputable section
namespace BoundaryDomains.Program

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator
variable {V : Type*} {d m k : ℕ} {F : Coeff}
variable {z : ℝ}

theorem pair_one (d m : ℕ) :
    diagonalPair ((1 : Square d), (1 : Square m)) = 1 := by
  change reindex finSumFinEquiv finSumFinEquiv (fromBlocks _ _ _ _) = _
  rw [fromBlocks_one,reindex_apply,submatrix_one_equiv]

theorem Feasible.pair {X : Table V d} {Y : Table V m} (hx : Feasible F X)
    (hy : Feasible F Y) :
    Feasible F (fun i => diagonalPair (X i,Y i)) := by
  intro v
  constructor
  · rw [Unitary.mem_iff,← map_star,← map_mul,← map_mul]
    change diagonalPair (star (X v) * X v, star (Y v) * Y v) = 1 ∧
      diagonalPair (X v * star (X v), Y v * star (Y v)) = 1
    obtain ⟨h₁,h₂⟩ := Unitary.mem_iff.mp (hx v).1
    obtain ⟨h₃,h₄⟩ := Unitary.mem_iff.mp (hy v).1
    rw [h₁,h₂,h₃,h₄,pair_one]
    exact ⟨rfl,rfl⟩
  · intro i j
    change F.admits (fromBlocks (X v) 0 0 (Y v)
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))
    rcases finSumFinEquiv.symm i with i|i <;> rcases finSumFinEquiv.symm j with j|j
    · exact (hx v).2 i j
    · exact F.zero
    · exact F.zero
    · exact (hy v).2 i j

theorem pair_eval (X : Table V d) (Y : Table V m) (f : Expr V) :
    eval (fun i => diagonalPair (X i,Y i)) f = diagonalPair (eval X f,eval Y f) := by
  induction f with
  | var => rfl
  | const q =>
    change (q:ℂ) • (1 : Square (d+m)) =
      diagonalPair ((q:ℂ) • ((1 : Square d), (1 : Square m)))
    rw [map_smul,pair_one]
  | add f g hf hg => rw [eval,hf,hg,← map_add]; rfl
  | mul f g hf hg => rw [eval,hf,hg,← map_mul]; rfl
  | adj f hf => rw [eval,hf,← star_eq_conjTranspose,← map_star]; rfl

theorem pad_trace (X : Table V d) (f : Expr V) (k m : ℕ) :
    let Z := eval (fun v => diagonalPair (amplify k (X v), (1:Square m))) f
    let A := eval X f
    let B := eval (fun _ : V => (1 : Square m)) f
    (Zᴴ * Z).trace = (Aᴴ * A).trace*k + (Bᴴ * B).trace := by
  dsimp only
  rw [pair_eval,amplified_eval,← star_eq_conjTranspose,← map_star,← map_mul]
  change (diagonalPair ((amplify k (eval X f))ᴴ * amplify k (eval X f), _)).trace = _
  rw [← amplify_star,← amplify_mul,Plateau.pair_trace,Plateau.amplify_trace]
  rfl

variable {J : Type*} [Fintype J]

theorem pad_charge (L : J → Expr V) (X : Table V d) (k m : ℕ) (hz : 0 ≤ z) :
    numerator L z (fun v => diagonalPair (amplify k (X v), (1:Square m))) =
    numerator L z X * k + numerator L z (fun _ : V => (1 : Square m)) := by
  simp only [numerator,pair_eval,amplified_eval,pair_count _ _ hz,
    repeated_count _ _ hz,Finset.sum_add_distrib,Finset.sum_mul]

theorem numerator_bound (L : J → Expr V) (X : Table V d) (z : ℝ) :
    numerator L z X ≤ Fintype.card J * d := by
  have h (j : J) : badCount (eval X (L j)) z ≤ d :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  simpa only [numerator,Finset.sum_const,Finset.card_univ,smul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h j)

end BoundaryDomains.Program
