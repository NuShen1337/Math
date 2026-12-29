import Theoretical.Foundations.CapExamples.TicketEscape

/-! # The three possible examples at the escaping endpoint with integer costs -/

noncomputable section
namespace BoundaryDomains.Tickets

open Filter Topology

variable {lo hi : ℕ → ℝ} {m n d : ℕ} {z t : ℝ}

theorem finite_tickets :
    ∃ A B C : Family,
      A.f = value (fun _ => 0) (fun _ => 1) ∧
      B.f = value (fun _ => 0) growing ∧
      C.f = value growing (fun _ => 1) ∧
      (A.boundedValue,A.limitValue) = (0,1) ∧
      (B.boundedValue,B.limitValue) = (0,1) ∧
      (C.boundedValue,C.limitValue) = (1,1) ∧
      (offers (fun _ => 0) (fun _ => 1)).escape = Set.Ioc 0 1 ∧
      (offers (fun _ => 0) growing).escape = Set.Ioo 0 1 ∧
      (offers growing (fun _ => 1)).escape = {1} := by
  obtain ⟨hm,h0,hu,htop⟩ := growing_bounds
  have f0 : Monotone (fun _ : ℕ => (0 : ℝ)) := monotone_const
  have f1 : Monotone (fun _ : ℕ => (1 : ℝ)) := monotone_const
  obtain ⟨A,ha⟩ := sample_family f0 f1 (fun _ => zero_le_one)
    (fun _ => le_rfl) (fun _ => le_rfl)
  obtain ⟨B,hb⟩ := sample_family f0 hm h0 (fun _ => le_rfl) (fun n => (hu n).le)
  obtain ⟨C,hc⟩ := sample_family hm f1 (fun n => (hu n).le) h0 (fun _ => le_rfl)
  obtain ⟨a₀,a₁⟩ := readings ha f1 (fun _ => zero_le_one) (fun _ => le_rfl)
  obtain ⟨b₀,b₁⟩ := readings hb hm h0 (fun n => (hu n).le)
  obtain ⟨c₀,c₁⟩ := readings hc f1 (fun n => (hu n).le) (fun _ => le_rfl)
  refine ⟨A,B,C,ha,hb,hc,?_,?_,?_,?_,?_,?_⟩
  · simp [a₀,a₁]
  · simp [b₀,b₁,htop]
  · simp [c₀,c₁,htop]
  · ext t
    simp [target f1,Set.mem_Ioc]
  · ext t
    simp [target hm,below_top,Set.mem_Ioo]
  · ext t
    rw [target f1,Set.mem_singleton_iff]
    constructor
    · rintro ⟨hl,_,ht⟩
      refine ht.antisymm ?_
      by_contra! h
      obtain ⟨n,hn⟩ := below_top.mpr h
      exact (hl n).not_ge hn
    · rintro rfl
      exact ⟨hu,0,le_rfl⟩

end BoundaryDomains.Tickets
