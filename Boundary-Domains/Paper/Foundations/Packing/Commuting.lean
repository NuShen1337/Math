import Paper.Foundations.Packing.JointAtoms
import Paper.Foundations.Costs.PriceLimit

/-! # The classical value of commuting tables -/

noncomputable section
namespace BoundaryDomains

open Matrix Filter
open scoped Matrix Matrix.Norms.L2Operator Classical Topology

variable {V : Type*} [Fintype V] {E : V → V → Prop} {G : SimpleGraph V}
  {d : ℕ} {P : Table V d} {l : ℝ} {F : Coeff}

theorem commuting_upper (he : ∀ u v, G.Adj u v → E u v ∨ E v u)
    (hd : 0 < d) (hp : ∀ v, IsProjection (P v)) (hc : ∀ u v, Commute (P u) (P v))
    (hl : 1 ≤ l) : score P - l * traceError E P ≤ G.indepNum := by
  have h := contribution_split he hp hc Finset.univ (projection_one d)
    (fun _ => Commute.one_right _) (by simp)
  rw [contribution,Finset.sum_sub_distrib,trace_one,Fintype.card_fin,Complex.natCast_re] at h
  simp only [Matrix.mul_one] at h
  have hcost := le_mul_of_one_le_left (traceError_nonneg E hp) hl
  refine (sub_le_sub_left hcost _).trans ?_
  rw [← traceScore_eq hp, traceScore,traceError,← sub_div]
  exact (div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr h

theorem Fits.zero_trace (h : Fits F E 0 P) : traceError E P = 0 := by
  have hz (u v) (hu : E u v) : P u * P v = 0 := norm_le_zero_iff.mp (h.edge u v hu)
  unfold traceError
  rw [div_eq_zero_iff]
  left
  refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun u _ => ?_
  split
  · rw [hz u v ‹_›]; simp
  · rfl

/-- An independent set gives a table at every order over every field. -/
theorem scalar_independent (ha : ∀ u v, E u v → G.Adj u v)
    (hd : 0 < d) (F : Coeff) {S : Finset V} (hs : G.IsIndepSet ↑S) :
    ∃ P : Table V d, Fits F E 0 P ∧ (∀ u v, Commute (P u) (P v)) ∧ score P = S.card := by
  let P : Table V d := fun v => if v ∈ S then 1 else 0
  have hp : Fits F E 0 P := by
    constructor
    · intro v
      unfold P
      split
      · exact projection_one _
      · exact projection_zero _
    · intro v i j
      unfold P
      split
      · exact admits_one_matrix _ _ _
      · exact F.zero
    · intro u v h
      have he := ha u v h
      by_cases hu : u ∈ S
      · have hv : v ∉ S := fun hv => hs hu hv he.ne he
        simp [P,hv]
      · simp [P,hu]
  refine ⟨P,hp,fun u v => ?_,?_⟩
  · unfold P
    split <;> simp
  · rw [← traceScore_eq hp.proj,traceScore]
    have hi : ∀ v, (P v).trace.re = if v ∈ S then (d:ℝ) else 0 := by
      intro v
      unfold P
      split <;> simp
    simp only [hi]
    simp [mul_div_cancel_right₀ _ (by positivity : (d:ℝ) ≠ 0)]

theorem commuting_exact (he : ∀ u v, G.Adj u v ↔ E u v ∨ E v u)
    (hd : 0 < d) (F : Coeff) :
    IsGreatest (commutingScores F E d) (G.indepNum : ℝ) := by
  obtain ⟨S,hS⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨P,hp,hc,hs⟩ := scalar_independent (fun u v h => (he u v).mpr (.inl h))
    hd F hS.isIndepSet
  refine ⟨⟨P,hp,hc,by rw [hs,hS.card_eq]⟩,?_⟩
  rintro _ ⟨Q,hq,hdq,rfl⟩
  have h := commuting_upper (fun u v => (he u v).mp) hd hq.proj hdq (le_refl 1)
  simpa [hq.zero_trace] using h

theorem commuting_maximum (he : ∀ u v, G.Adj u v ↔ E u v ∨ E v u) (hl : 1 ≤ l) :
    IsGreatest (commutingRewards E l) (G.indepNum : ℝ) := by
  obtain ⟨P,hp,hc,hs⟩ := (commuting_exact he one_pos .rational).1
  refine ⟨⟨1,one_pos,P,hp.proj,hc,by simp [hs,hp.zero_trace]⟩,?_⟩
  rintro _ ⟨d,hd,Q,hq,hc',rfl⟩
  exact commuting_upper (fun u v => (he u v).mp) hd hq hc' hl

theorem commuting_beta (he : ∀ u v, G.Adj u v ↔ E u v ∨ E v u) (hl : 1 ≤ l) :
    sSup (commutingRewards E l) = (G.indepNum : ℝ) := by
  exact (commuting_maximum he hl).csSup_eq

end BoundaryDomains
