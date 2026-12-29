import Theoretical.Inverse.JointSlack.AttachedRoutes
import Paper.Inverse.Assembly.Transfer

/-! # The cap shift preserves actual maximizing orders and all endpoint readings -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Asymptotics
open scoped Classical ENat

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
  {E : V → V → Prop} {F : Coeff} {z a b u v ε c C α β : ℝ} {d D m k p q Q : ℕ}

theorem maximum_of_envelope (h : envelope F E z = a) (hd : Minimum F E z a d) :
    IsGreatest (spectrum F E z) a := by
  obtain ⟨hp,P,hP,hs⟩ := hd.hit
  refine ⟨⟨d,hp,P,hP,le_antisymm ((hP.le_envelope hp).trans_eq h) hs⟩,?_⟩
  rintro _ ⟨m,hm,T,hT,rfl⟩
  exact (hT.le_envelope hm).trans_eq h

theorem aligned_minimum (r : V) (hk : 0 < k) (hQ : q+k=Q) (hz : 0 ≤ z)
    (hu : z ≤ 1/2) (h : envelope F G.Adj z = q) (hd : Minimum F G.Adj z q d) :
    IsGreatest (spectrum F (attachStar G r k).Adj z) (Q:ℝ) ∧
    Minimum F (attachStar G r k).Adj z Q d := by
  rw [← hQ,Nat.cast_add]
  have ht := star_transfer G r hk
  have hm : Minimum F (attachStar G r k).Adj z (↑q+↑k) d := by
    refine ⟨ht.build hz hu hd.hit,fun m h' => hd.lower m ?_⟩
    have h₁ := ht.read hz hu h'
    rwa [one_mul] at h₁
  obtain ⟨hl,hb⟩ := ht.sandwich F hz hu
  rw [one_mul,h] at hb
  rw [h] at hl
  exact ⟨maximum_of_envelope (le_antisymm hb hl) hm,hm⟩

theorem aligned_readings (r : V) (hk : 0 < k) (hQ : q+k=Q)
    (hr : strict .rational G.Adj = q) (hc : strict .complex G.Adj = q)
    (hs : ∀ F, soft F G.Adj = q) (F : Coeff) :
    strict F (attachStar G r k).Adj = Q ∧ soft F (attachStar G r k).Adj = Q := by
  have ht := star_transfer G r hk
  rw [ht.strict_eq,ht.soft_eq,hs,← hQ,Nat.cast_add]
  have hs' : strict F G.Adj = q := by
    cases F with
    | rational => exact hr
    | complex => exact hc
    | real => exact (real_eq_complex _ le_rfl).trans hc
    | gaussian => exact (rational_eq_gaussian _ le_rfl).symm.trans hr
  exact ⟨by rw [hs'],rfl⟩

end BoundaryDomains.Joint
