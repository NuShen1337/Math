import Paper.Foundations.Packing.JoinBounds

/-! # All physical orders after the unit-gap join -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {F : Coeff} {k d : ℕ} {z : ℝ}

theorem Reaches.enlarge_rational {E : V → V → Prop} {a : ℝ}
    (h : Reaches .rational E z a d) (F : Coeff) : Reaches F E z a d := by
  obtain ⟨hd,P,hp,hs⟩ := h
  refine ⟨hd,P,hp.extend ?_,hs⟩
  rintro _ ⟨q,rfl⟩
  exact F.rational_scalar q

theorem join_window (hz : 0 < z) (hu : z ≤ 1/2^28) :
    0 < z/(1-z) ∧ z/(1-z) ≤ 1/2^27 := by
  have h : 0 < 1-z := by linarith
  exact ⟨div_pos hz h,(div_le_iff₀ h).mpr (by linarith)⟩

theorem join_full (F : Coeff) (hz : 0 < z) (hu : z ≤ 1/2^28)
    (hcap : ∀ t, 0 < t → t ≤ 1/2^27 → envelope .complex G.Adj t ≤ (k:ℝ)+1)
    (hfull : ∀ t, 0 < t → t ≤ 1/2^27 → ∃ d, Reaches .complex G.Adj t ((k:ℝ)+1) d) :
    IsGreatest (spectrum F (graphJoin G (⊥ : SimpleGraph (Fin k))).Adj z) ((k:ℝ)+1) := by
  obtain ⟨h₁,h₂⟩ := join_window hz hu
  have ht : envelope F (graphJoin G (⊥ : SimpleGraph (Fin k))).Adj z ≤ (k:ℝ)+1 :=
    join_cap hz.le (by linarith) (hcap _ h₁ h₂) (by simp)
  have hb : ∀ d, 0 < d → ∀ P : Table (V ⊕ Fin k) d,
      Fits F (graphJoin G (⊥ : SimpleGraph (Fin k))).Adj z P → score P ≤ (k:ℝ)+1 :=
    fun _ hd _ hp => (hp.le_envelope hd).trans ht
  obtain ⟨d,hd⟩ := hfull (z/2) (by linarith) (by linarith)
  obtain ⟨hpos,P,hp,hs⟩ := (hd.realify.rational_of_real
    (show z/2 < z by linarith)).enlarge_rational F
  let H := (⊥ : SimpleGraph (Fin k))
  have hq := join_zero_right H hp hz.le
  refine ⟨⟨_,hpos,_,hq,le_antisymm (hb _ hpos _ hq) ?_⟩,?_⟩
  · rwa [padded_left]
  · rintro _ ⟨m,hm,Q,hQ,rfl⟩
    exact hb m hm Q hQ

/-- Volume I, the join step in Theorem 25.2. The hypotheses are the
strict upper bound and the small-window conclusions for the first side
of the join from Proposition 25.1. -/
theorem unit_join (F : Coeff) (hs : strict .complex G.Adj ≤ k)
    (hcap : ∀ t, 0 < t → t ≤ 1/2^27 → envelope .complex G.Adj t ≤ (k:ℝ)+1)
    (hfull : ∀ t, 0 < t → t ≤ 1/2^27 → ∃ d, Reaches .complex G.Adj t ((k:ℝ)+1) d) :
    let J := graphJoin G (⊥ : SimpleGraph (Fin k))
    (∀ d, 0 < d → optimum F J.Adj d 0 = k) ∧
    (∀ z, 0 < z → z ≤ 1/2^28 → IsGreatest (spectrum F J.Adj z) ((k:ℝ)+1)) ∧
    strict F J.Adj = k ∧ soft F J.Adj = (k:ℝ)+1 := by
  let J := graphJoin G (⊥ : SimpleGraph (Fin k))
  have hmax (z) (hz : 0 < z) (hu : z ≤ 1/2^28) := join_full F hz hu hcap hfull
  refine ⟨fun _ hd => join_constant F hd hs,hmax,le_antisymm ?_ ?_,le_antisymm ?_ ?_⟩
  · exact envelope_le le_rfl fun _ hd _ hp => hp.le_optimum.trans_eq (join_constant F hd hs)
  · rw [← join_constant F one_pos hs]
    exact optimum_le_envelope F _ one_pos le_rfl
  · have h := hmax (1/2^28) (by norm_num) le_rfl
    exact (soft_le_envelope F J.Adj (by norm_num : (0:ℝ) < 1/2^28)).trans_eq h.csSup_eq
  · refine le_soft fun t ht => ?_
    have hz : 0 < min t (1/2^28) := lt_min ht (by norm_num)
    have h := hmax _ hz (min_le_right _ _)
    exact h.csSup_eq.symm.le.trans (envelope_mono F J.Adj hz.le (min_le_left _ _))

end BoundaryDomains
