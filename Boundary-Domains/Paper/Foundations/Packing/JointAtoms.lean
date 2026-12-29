import Statement.Foundations.Experiments.CommutingData
import Theoretical.Foundations.Coefficients.FieldSupport
import Paper.Foundations.Packing.GameTrace
import Theoretical.Foundations.Tables.Edge

/-! # Splitting a commuting table into simultaneous eigenspaces -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped Matrix Classical

variable {V : Type*} [Fintype V] {E : V → V → Prop} {G : SimpleGraph V}
  {d : ℕ} {P : Table V d} {D A : Square d}

theorem IsProjection.product (ha : IsProjection A) (hd : IsProjection D)
    (hc : Commute A D) : IsProjection (A*D) := by
  constructor
  · rw [conjTranspose_mul,ha.hermitian,hd.hermitian,hc.eq]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc D,hc.symm.eq,Matrix.mul_assoc A D D,
        hd.idem,← Matrix.mul_assoc,ha.idem]

theorem contribution_add (E : V → V → Prop) (P : Table V d) (D A : Square d) :
    contribution E P (D+A) = contribution E P D + contribution E P A := by
  unfold contribution
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.mul_add,trace_add,Complex.add_re,← add_sub_add_comm]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  split <;> simp [Matrix.mul_add]

/-- Delete every selected vertex with a selected incoming neighbor.
What remains is independent, regardless of the chosen orientation. -/
theorem contribution_atom (he : ∀ u v, G.Adj u v → E u v ∨ E v u)
    (hd : IsProjection D) (h : ∀ v, P v * D = 0 ∨ P v * D = D) :
    contribution E P D ≤ (G.indepNum : ℝ) * D.trace.re := by
  let B := fun v => P v * D = D
  let S := Finset.univ.filter (fun v => B v ∧ ∀ u, E u v → ¬B u)
  have hs (v : V) : v ∈ S ↔ B v ∧ ∀ u, E u v → ¬B u := by simp [S]
  have hi : G.IsIndepSet ↑S := by
    intro u hu v hv _ hadj
    obtain ⟨hu,hu'⟩ := (hs u).mp hu
    obtain ⟨hv,hv'⟩ := (hs v).mp hv
    rcases he u v hadj with h₁|h₂
    · exact hv' u h₁ hu
    · exact hu' v h₂ hv
  have hpos : 0 ≤ D.trace.re := by rw [hd.trace_eq_rank,Complex.natCast_re]; positivity
  have hn (v u : V) : 0 ≤ if E u v then (P u * (P v * D)).trace.re else 0 := by
    split
    · rcases h v with h₁|h₁
      · simp [h₁]
      · rw [h₁]
        rcases h u with h₂|h₂
        · simp [h₂]
        · rwa [h₂]
    · exact le_rfl
  calc
    _ ≤ ∑ v, if v ∈ S then D.trace.re else 0 := by
      refine Finset.sum_le_sum fun v _ => ?_
      have hnn := Finset.sum_nonneg (s := Finset.univ) fun u _ => hn v u
      by_cases hv : v ∈ S
      · rw [ite_eq_left hv,show P v * D = D from ((hs v).mp hv).1]
        exact sub_le_self _ (by simpa only [show P v * D = D from ((hs v).mp hv).1] using hnn)
      rw [ite_eq_right hv]
      apply sub_nonpos.mpr
      rcases h v with h₁|h₁
      · simpa only [h₁,trace_zero,Complex.zero_re] using hnn
      have hbad : ¬∀ u, E u v → ¬B u := fun t => hv ((hs v).mpr ⟨h₁,t⟩)
      push Not at hbad
      obtain ⟨u,hu,hu'⟩ := hbad
      have hle := Finset.single_le_sum (fun i _ => hn v i) (Finset.mem_univ u)
      rw [ite_eq_left hu] at hle
      rw [show P u * (P v * D) = P v * D from by rw [h₁]; exact hu'] at hle
      exact hle
    _ = (S.card : ℝ) * D.trace.re := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hi.card_le_indepNum) hpos

/-- Resolve one projection at a time. The two summands carry the same
already resolved eigenvalues as their parent. -/
theorem contribution_split (he : ∀ u v, G.Adj u v → E u v ∨ E v u)
    (hp : ∀ v, IsProjection (P v)) (hc : ∀ u v, Commute (P u) (P v))
    (S : Finset V) (hd : IsProjection D) (hD : ∀ v, Commute (P v) D)
    (h : ∀ v, v ∉ S → P v * D = 0 ∨ P v * D = D) :
    contribution E P D ≤ (G.indepNum : ℝ) * D.trace.re := by
  induction S using Finset.induction_on generalizing D with
  | empty => exact contribution_atom he hd fun v => h v (Finset.notMem_empty _)
  | @insert u S _ ih =>
    let A := P u * D
    have ha : IsProjection A := (hp u).product hd (hD u)
    have hda : D*A = A := by
      unfold A
      rw [← Matrix.mul_assoc,(hD u).symm.eq,Matrix.mul_assoc,hd.idem]
    have hca (v) : Commute (P v) A := (hc v u).mul_right (hD v)
    have hres (v) (hv : v ∉ S) :
        (P v*A = 0 ∨ P v*A = A) ∧ (P v*(D-A) = 0 ∨ P v*(D-A) = D-A) := by
      rw [Matrix.mul_sub]
      by_cases hu : v = u
      · subst v
        have heu : P u * A = A := by unfold A; rw [← Matrix.mul_assoc,(hp u).idem]
        exact ⟨Or.inr heu,Or.inl (by rw [heu,show P u * D = A from rfl,sub_self])⟩
      have hev : P v * A = P u * (P v * D) := by
        unfold A
        rw [← Matrix.mul_assoc,(hc v u).eq,Matrix.mul_assoc]
      rcases h v (by simp [hu,hv]) with hx|hx
      · rw [hev,hx,Matrix.mul_zero,sub_zero]
        exact ⟨Or.inl rfl,Or.inl rfl⟩
      · rw [hev,hx]
        exact ⟨Or.inr rfl,Or.inr rfl⟩
    have h₁ := ih ha hca (fun v hv => (hres v hv).1)
    have h₂ := ih (hd.diff ha hda) (fun v => (hD v).sub_right (hca v))
      (fun v hv => (hres v hv).2)
    have hb := add_le_add h₂ h₁
    rw [← contribution_add,sub_add_cancel,trace_sub,Complex.sub_re] at hb
    linarith

end BoundaryDomains
