import Theoretical.Inverse.MomentAverage.ShiftUnitary

/-! # One orbit visits every piece exactly once -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open scoped CStarAlgebra Fin.CommRing

variable {R : Type} [CStarAlgebra R] [PartialOrder R] {τ : R → ℂ} {A B P Q X Y V W : R} {m n : ℕ}

theorem TraceGrid.all_pieces [NeZero n] (D : TraceGrid τ n)
    (h : ∀ i, W * D.piece i * star W = D.piece (i+1)) (i : Fin n) :
    ∑ j ∈ range n, W^j * D.piece i * (star W)^j = 1 := by
  have hpow (j : ℕ) : W^j * D.piece i * (star W)^j = D.piece (i + (j:Fin n)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' W,pow_succ (star W),Nat.cast_succ,← add_assoc]
      simpa only [mul_assoc] using
        (congrArg (fun X => W * X * star W) ih).trans (h _)
  simp_rw [hpow]
  rw [← Fin.sum_univ_eq_sum_range (fun j => D.piece (i + (j:Fin n))) n]
  simpa using (Fintype.sum_equiv (Equiv.addLeft i) (fun j => D.piece (i+j))
    D.piece (fun _ => rfl)).trans D.total

theorem TraceGrid.level_sum [NeZero n] (D : TraceGrid τ n)
    (h : ∀ i, W * D.piece i * star W = D.piece (i+1)) (k : ℕ) (hk : k ≤ n) :
    ∑ j ∈ range n, W^j * D.level k * (star W)^j = (k:ℝ) • (1:R) := by
  induction k with
  | zero => simp [D.first]
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    have hx : D.level (k+1) = D.piece i + D.level k := by simp [piece,i]
    simp only [hx,mul_add,add_mul,sum_add_distrib,D.all_pieces h,ih (by omega),
      Nat.cast_succ,add_smul,one_smul,add_comm]

end BoundaryDomains.Tracial
