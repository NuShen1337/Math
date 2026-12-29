import Statement.Inverse.PauliPairs.PairData
import Theoretical.Inverse.PauliPairs.Bisect

/-! # Divisibility on any projection invariant under the remaining pairs -/

noncomputable section
namespace BoundaryDomains.Pauli

open Matrix Finset Forms Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}

variable {X : Table (V × Bool) d}

theorem commute_other (h : ∀ i, FixedAt partner X i)
    {i j : V} (hne : i ≠ j) (u v : Bool) :
    X (i,u) * X (j,v) = X (j,v) * X (i,u) := by
  simpa [partner,hne,phase_false] using h (i,u) (j,v)

theorem opposite (h : ∀ i, FixedAt partner X i) (i : V) :
    X (i,false) * X (i,true) = -(X (i,true) * X (i,false)) := by
  simpa [partner,phase_true] using h (i,false) (i,true)

theorem divides_rank (hx : ∀ i, Symmetry 1 (X i)) (h : ∀ i, FixedAt partner X i)
    (S : Finset V) (hp : IsProjection P)
    (hc : ∀ i ∈ S, ∀ b : Bool, P * X (i,b) = X (i,b) * P) :
    2^S.card ∣ P.rank := by
  induction S using Finset.induction_on generalizing P with
  | empty => simp
  | @insert i S hn ih =>
    have ha := hc i (mem_insert_self _ _) false
    have hb := hc i (mem_insert_self _ _) true
    rw [card_insert_of_notMem hn,pow_succ',double_rank hp (hx _) (hx _) ha hb (opposite h i)]
    apply Nat.mul_dvd_mul_left
    refine ih (cut_proj hp (hx _) ha) ?_
    intro j hj b
    have he : i ≠ j := fun hij => hn (hij.symm ▸ hj)
    exact cut_commute (hc j (mem_insert_of_mem hj) b) (commute_other h he _ _)

theorem divides_order [Fintype V] (hx : ∀ i, Symmetry 1 (X i)) (h : ∀ i, FixedAt partner X i) :
    2^Fintype.card V ∣ d := by
  have hr := divides_rank hx h univ (projection_one d) (by simp)
  simpa using hr

end BoundaryDomains.Pauli
