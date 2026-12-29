import Theoretical.Foundations.CapExamples.TicketValues

/-! # Agreement of all three readings with a full unit lost at the first budget -/

noncomputable section
namespace BoundaryDomains.Tickets

open Filter Topology

variable {lo hi : ℕ → ℝ} {m n d : ℕ} {z t : ℝ}

theorem first_budget :
    ∃ A : Family,
      (∀ d z, 0 ≤ z → IsGreatest {s | ∃ p, two_caps.cost p ≤ d+1 ∧
        two_caps.error p ≤ z ∧ two_caps.score p = s} (A.f d z)) ∧
      A.exactValue = 1 ∧ A.boundedValue = 1 ∧ A.limitValue = 1 ∧
      A.localLimit 0 - A.base 0 = 1 ∧ ∀ z, 0 < z → A.f 0 z - A.base 0 = 1 := by
  let f := fun (d : ℕ) (z : ℝ) => if d = 0 ∧ z ≤ 0 then (0:ℝ) else 1
  have hb (d z) : 0 ≤ f d z ∧ f d z ≤ 1 := by unfold f; split <;> norm_num
  have hc (z : ℝ) : Monotone (fun d => f d z) := by
    intro i j h
    change f i z ≤ f j z
    unfold f
    split_ifs <;> grind
  have hw (d : ℕ) : MonotoneOn (f d) (Set.Ici 0) := by
    intro z _ w _ he
    unfold f
    split_ifs <;> grind
  let A : Family := ⟨f,0,1,fun d z _ => hb d z,fun z _ => hc z,hw⟩
  have h0 : A.base 0 = 0 := by simp [Family.base,A,f]
  have h1 : A.base 1 = 1 := by simp [Family.base,A,f]
  have hz (z) (hz : 0 < z) : A.f 0 z = 1 := by simp [A,f,hz.not_ge]
  have hx : 1 ≤ A.exactValue := h1.ge.trans (A.le_allOrders 1 le_rfl)
  have hl : A.limitValue ≤ 1 := (A.limit_le one_pos).trans (ciSup_le fun n => (hb n 1).2)
  have he := A.three_values
  have hv : A.localLimit 0 = 1 := by
    refine le_antisymm ((A.local_le_bounded 0).trans (he.2.trans hl)) ?_
    exact le_ciInf fun z => (hz _ z.property).ge
  refine ⟨A,?_,(he.1.trans (he.2.trans hl)).antisymm hx,
    (he.2.trans hl).antisymm (hx.trans he.1),hl.antisymm (hx.trans (he.1.trans he.2)),
    by rw [hv,h0,sub_zero],fun z h => by rw [hz z h,h0,sub_zero]⟩
  intro d z h
  change IsGreatest _ (f d z)
  constructor
  · by_cases hd : d = 0
    · subst d
      rcases h.eq_or_lt with he|he
      · subst z
        exact ⟨(false,0),le_rfl,le_rfl,by simp [two_caps,f]⟩
      · obtain ⟨n,hn⟩ := small he
        exact ⟨(true,n),by simp [two_caps],hn.le,by simp [two_caps,f,he.not_ge]⟩
    · exact ⟨(false,1),by simp [two_caps]; omega,h,by simp [two_caps,f,hd]⟩
  · rintro _ ⟨⟨b,n⟩,hp,ht,rfl⟩
    unfold f
    split
    · next he =>
      obtain ⟨rfl,hz'⟩ := he
      cases b
      · by_cases hn : n = 0
        · simp [two_caps,hn]
        · simp [two_caps,hn] at hp
      · exact ((radius_pos n).not_ge (ht.trans hz')).elim
    · simp only [two_caps]
      split <;> norm_num

end BoundaryDomains.Tickets
