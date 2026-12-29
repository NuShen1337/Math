import Theoretical.Inverse.DiagramInput.FirstRecord

/-! # Partial sums are projections and the final trace is total rank -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open Payment
variable {f : ℕ → Mark} {T : ℕ → ℕ} {l m j i : ℕ} {g : Core → Square d}
  {e : Finset (Fin n × Fin n)} {G : SimpleGraph (Fin n)} {P Z W : Square d} {q : Table (Fin n) d}

theorem pool_stock [NeZero n] (hp : ∀ i, IsProjection (q i)) :
    pool (stocked q) n=bank q := by
  rw [pool,← Fin.sum_univ_eq_sum_range,bank]
  exact sum_congr rfl (fun i _ => portion_stock hp i)

theorem pool_part [NeZero n] (hp : ∀ i, IsProjection (q i)) (hk : k ≤ n) :
    pool (stocked q) k=bank (firstPart q k) := by
  have he : range k=(range n).filter (fun i => i<k) := by
    ext i
    simp only [mem_range,mem_filter]
    omega
  rw [pool,he,sum_filter,← Fin.sum_univ_eq_sum_range,bank]
  refine sum_congr rfl fun i _ => ?_
  rw [firstPart,portion_stock hp]
  split
  · rfl
  · rw [place_zero]

theorem in_pool [NeZero n] (hp : ∀ i, IsProjection (q i)) (he : ∀ i, Entries F (q i))
    (k : ℕ) (hk : k ≤ n) : InBox F (pool (stocked q) k) := by
  rw [pool_part hp hk]
  apply InBox.proj (bank_proj _) (bank_entries _)
  · intro i
    unfold firstPart
    split
    · exact hp i
    · exact ⟨by simp,by simp⟩
  · intro i
    unfold firstPart
    split
    · exact he i
    · exact Entries.zero _

theorem bank_rank (hp : ∀ i, IsProjection (q i)) : (bank q).rank=totalRank q := by
  have he (i : Fin n) : (place i (q i)).trace=(q i).trace := by
    rw [place,Matrix.trace_mul_comm,← Matrix.mul_assoc,slot_self,Matrix.one_mul]
  have e : ((bank q).rank:ℂ)=(totalRank q:ℂ) := by
    rw [← (bank_proj hp).trace_eq_rank,bank,trace_sum,totalRank,Nat.cast_sum]
    exact sum_congr rfl (fun i _ => (he i).trans (hp i).trace_eq_rank)
  exact_mod_cast e

end BoundaryDomains.Controller
