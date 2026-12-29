import Statement.Inverse.Neutral.Switchboard
import Theoretical.Inverse.Clocks.Clock

/-! # The two shuffles and their ordered outputs -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

theorem shuffle_injective (b : Bool) (n : ℕ) : Function.Injective (shuffle (n:=n) b) := by
  intro i j h
  apply Fin.ext
  have he := congrArg Fin.val h
  cases b <;> simp [shuffle,low,high,apply_ite Fin.val] at he <;>
    split_ifs at he <;> omega

theorem shuffle_permutation (b : Bool) (n : ℕ) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, e i = shuffle b i := by
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp
    (shuffle_injective b n)),fun _ => rfl⟩

theorem Trajectory.high_value (a : Trajectory p q) (i : Fin (2^N)) :
    a.values N (high i) = 1 := by
  have ht : 2^N < 2*((high i).val+1) := by simp only [high]; omega
  have hl := top_level ht
  rw [show (2*((high i).val+1)+1)/2 = (high i).val+1 by omega] at hl
  exact (congrArg a.ρ hl).trans a.start

theorem Trajectory.low_error (a : Trajectory p q) (i : Fin (2^N)) :
    (a.values N (low i) : ℝ) - a.nextValues N i =
      if i.val = 0 then a.error N else 0 := by
  have h := binary_matching (fun j => (a.ρ j:ℝ)) (by simp [a.start]) N
    (Nat.succ_pos i.val)
  rw [ite_eq_left (show i.val.succ ≤ 2^N by omega),show (i.val.succ+1)/2 = i.val/2+1 by omega] at h
  simpa [values,nextValues,low,error] using h

end BoundaryDomains.Clock
