import Theoretical.Foundations.Tables.Amplification
import Statement.Inverse.Construction.Definitions
import Mathlib.Combinatorics.SimpleGraph.Sum

/-! # Disjoint sums in the same physical space -/

noncomputable section
namespace BoundaryDomains

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {F : Coeff} {d m : ℕ} {z a b : ℝ}

/-- There are no cross constraints. Both halves must still use the same order. -/
theorem fits_sum_iff {P : Table (V ⊕ W) d} :
    Fits F (G ⊕g H).Adj z P ↔
      Fits F G.Adj z (fun u => P (.inl u)) ∧ Fits F H.Adj z (fun v => P (.inr v)) := by
  constructor
  · intro h
    exact ⟨⟨fun _ => h.proj _,fun _ => h.coeff _,fun _ _ e => h.edge _ _ e⟩,
           ⟨fun _ => h.proj _,fun _ => h.coeff _,fun _ _ e => h.edge _ _ e⟩⟩
  · rintro ⟨hl,hr⟩
    constructor
    · rintro (u|v)
      · exact hl.proj u
      · exact hr.proj v
    · rintro (u|v)
      · exact hl.coeff u
      · exact hr.coeff v
    · rintro (u|u) (v|v) e
      · exact hl.edge u v e
      · simp [SimpleGraph.sum_adj] at e
      · simp [SimpleGraph.sum_adj] at e
      · exact hr.edge u v e

variable [Fintype V] [Fintype W]

theorem score_sum (P : Table (V ⊕ W) d) :
    score P = score (fun u => P (.inl u)) + score (fun v => P (.inr v)) := by
  simp only [score,totalRank,Fintype.sum_sum_type,Nat.cast_add,add_div]

theorem combine (hg : Reaches F G.Adj z a d) (hh : Reaches F H.Adj z b d) :
    Reaches F (G ⊕g H).Adj z (a+b) d := by
  obtain ⟨hd,P,hp,ha⟩ := hg
  obtain ⟨_,Q,hq,hb⟩ := hh
  refine ⟨hd,Sum.elim P Q,fits_sum_iff.mpr ⟨hp,hq⟩,?_⟩
  rw [score_sum]
  exact add_le_add ha hb

/-- Synchronization by the least common multiple. -/
theorem combine_lcm (hg : Reaches F G.Adj z a d) (hh : Reaches F H.Adj z b m) :
    Reaches F (G ⊕g H).Adj z (a+b) (Nat.lcm d m) := by
  have h := Nat.lcm_pos hg.1 hh.1
  exact combine (hg.multiple h (Nat.dvd_lcm_left d m)) (hh.multiple h (Nat.dvd_lcm_right d m))

theorem optimum_sum (F : Coeff) (G : SimpleGraph V) (H : SimpleGraph W)
    (hd : 0 < d) (hz : 0 ≤ z) :
    optimum F (G ⊕g H).Adj d z = optimum F G.Adj d z + optimum F H.Adj d z := by
  apply le_antisymm
  · obtain ⟨P,hp,he⟩ := optimum_attained F (G ⊕g H).Adj d hz
    obtain ⟨hl,hr⟩ := fits_sum_iff.mp hp
    rw [← he,score_sum]
    exact add_le_add hl.le_optimum hr.le_optimum
  · exact (reaches_iff hd hz).mp (combine ((reaches_iff hd hz).mpr le_rfl)
      ((reaches_iff hd hz).mpr le_rfl))

theorem envelope_sum (F : Coeff) (G : SimpleGraph V) (H : SimpleGraph W) (hz : 0 ≤ z) :
    envelope F (G ⊕g H).Adj z = envelope F G.Adj z + envelope F H.Adj z := by
  apply le_antisymm
  · refine envelope_le hz fun d hd P hp => ?_
    obtain ⟨hl,hr⟩ := fits_sum_iff.mp hp
    rw [score_sum]
    exact add_le_add (hl.le_envelope hd) (hr.le_envelope hd)
  · rw [← le_sub_iff_add_le]
    refine envelope_le hz fun d hd P hp => ?_
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    refine envelope_le hz fun m hm Q hq => ?_
    rw [le_sub_iff_add_le, add_comm]
    obtain ⟨hpos,T,ht,hl⟩ := combine_lcm
      (show Reaches F G.Adj z (score P) d from ⟨hd,P,hp,le_rfl⟩)
      (show Reaches F H.Adj z (score Q) m from ⟨hm,Q,hq,le_rfl⟩)
    exact hl.trans (ht.le_envelope hpos)

theorem strict_sum (F : Coeff) (G : SimpleGraph V) (H : SimpleGraph W) :
    strict F (G ⊕g H).Adj = strict F G.Adj + strict F H.Adj :=
  envelope_sum F G H le_rfl

/-- Both readings use the smaller of two positive windows. -/
theorem soft_sum (F : Coeff) (G : SimpleGraph V) (H : SimpleGraph W) :
    soft F (G ⊕g H).Adj = soft F G.Adj + soft F H.Adj := by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    refine le_soft fun u hu => ?_
    rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
    refine le_soft fun v hv => ?_
    have h := soft_le_envelope F (G ⊕g H).Adj (lt_min hu hv)
    rw [envelope_sum F G H (lt_min hu hv).le] at h
    rw [sub_le_iff_le_add,add_comm]
    exact h.trans (add_le_add (envelope_mono _ _ (lt_min hu hv).le (min_le_left u v))
      (envelope_mono _ _ (lt_min hu hv).le (min_le_right u v)))
  · refine le_soft fun z hz => ?_
    rw [envelope_sum _ _ _ hz.le]
    exact add_le_add (soft_le_envelope _ _ hz) (soft_le_envelope _ _ hz)

/-- Saturation is componentwise only under two bounds at the tested window. -/
theorem full_sum_iff (ha : envelope F G.Adj z ≤ a) (hb : envelope F H.Adj z ≤ b) :
    Reaches F (G ⊕g H).Adj z (a+b) d ↔ Reaches F G.Adj z a d ∧ Reaches F H.Adj z b d := by
  refine ⟨?_,fun h => combine h.1 h.2⟩
  rintro ⟨hd,P,hp,hs⟩
  obtain ⟨hl,hr⟩ := fits_sum_iff.mp hp
  rw [score_sum] at hs
  exact ⟨⟨hd,_,hl,by linarith [(hr.le_envelope hd).trans hb]⟩,
    ⟨hd,_,hr,by linarith [(hl.le_envelope hd).trans ha]⟩⟩

end BoundaryDomains
