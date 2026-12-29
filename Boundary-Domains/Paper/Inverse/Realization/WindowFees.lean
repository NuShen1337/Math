import Statement.Inverse.Construction.SlopeData
import Paper.Foundations.Packing.GameTrace
import Theoretical.Foundations.Tables.Edge

/-! # The two costs and the loss of the spectral correction -/

noncomputable section
namespace BoundaryDomains.Plateau

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type*} [Fintype V] {E : V → V → Prop} {i : Aggregation} {d n k l : ℕ}
  {P : Table V d} {Q : Table V n} {x z q δ a b t : ℝ}

theorem mem_edges {e : V × V} : e ∈ edges E ↔ E e.1 e.2 := by
  simp [edges]

theorem worst_le (hx : 0 ≤ x) (h : ∀ e ∈ edges E, overlap P e ≤ x) :
    expense .worst E P ≤ x := by
  apply Finset.max'_le
  intro y hy
  rcases mem_insert.mp hy with rfl|hy
  · exact hx
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact h e he

theorem le_worst {e : V × V} (he : e ∈ edges E) (P : Table V d) :
    overlap P e ≤ expense .worst E P := by
  exact le_max' _ _ (mem_insert_of_mem (mem_image_of_mem (overlap P) he))

theorem total_error (E : V → V → Prop) (P : Table V d) :
    expense .total E P = traceError E P := by
  rw [expense,edges,traceError]
  unfold overlap
  rw [← sum_div,sum_filter,Fintype.sum_prod_type,sum_comm]

theorem nonnegative (i : Aggregation) (E : V → V → Prop) (hp : ∀ v, IsProjection (P v)) :
    0 ≤ expense i E P := by
  cases i with
  | total => rw [total_error]; exact traceError_nonneg E hp
  | worst => exact le_max' _ _ (mem_insert_self _ _)

theorem full_fee (h : (edges E).Nonempty) (i : Aggregation) :
    expense i E (fun _ => (1 : Square 1)) = fee i E := by
  have he (e : V × V) : overlap (fun _ => (1 : Square 1)) e = 1 := by simp [overlap]
  cases i with
  | total => simp [expense,he,fee]
  | worst =>
    obtain ⟨e,he'⟩ := h
    exact le_antisymm (worst_le zero_le_one (fun a _ => (he a).le))
      ((he e).symm.le.trans (le_worst he' _))

theorem full_score (V : Type*) [Fintype V] :
    score (fun _ : V => (1 : Square 1)) = Fintype.card V := by
  simp [score,totalRank,rank_one]

theorem fee_pos (h : (edges E).Nonempty) (i : Aggregation) : 0 < fee i E := by
  cases i with
  | total => exact Nat.cast_pos.mpr (card_pos.mpr h)
  | worst => exact zero_lt_one

theorem operator_bound (i : Aggregation) (hd : 0 < d) (hp : Fits .complex E z P) :
    expense i E P ≤ fee i E*z^2 := by
  have he (e : V × V) (h : e ∈ edges E) : overlap P e ≤ z^2 := by
    rw [overlap,div_le_iff₀ (by positivity : (0:ℝ) < d),mul_comm]
    exact hp.trace_window e.1 e.2 (mem_edges.mp h)
  cases i with
  | worst => rw [fee,one_mul]; exact worst_le (sq_nonneg _) he
  | total => exact (sum_le_card_nsmul _ _ _ he).trans_eq (nsmul_eq_mul _ _)

theorem total_le (i : Aggregation) (E : V → V → Prop) (P : Table V d) :
    fee i E * traceError E P ≤ (edges E).card * expense i E P := by
  rw [← total_error]
  cases i with
  | total => exact le_rfl
  | worst =>
    rw [fee,one_mul,expense]
    exact (sum_le_card_nsmul _ _ _ (fun _ he => le_worst he P)).trans_eq (nsmul_eq_mul _ _)

theorem edge_exists (hq : q < Fintype.card V)
    (h : envelope .complex E δ = q) : (edges E).Nonempty := by
  by_contra hh
  have ht : Fits .complex E δ (fun _ => (1 : Square 1)) := by
    refine ⟨fun _ => projection_one 1,fun _ _ _ => trivial,fun u v he => ?_⟩
    exact (hh ⟨(u,v),mem_edges.mpr he⟩).elim
  have hc := ht.le_envelope one_pos
  rw [h,full_score] at hc
  exact hq.not_ge hc

end BoundaryDomains.Plateau
