import Paper.Inverse.Programs.OrderWindow
import Statement.Inverse.Construction.Definitions

/-! # Consequences of the fixed-order compilation estimates, II, 7 and 17 -/

noncomputable section
namespace BoundaryDomains.Program

variable {V J W : Type*} [Fintype J] [Fintype W]
  {L : J → Expr V} {E : W → W → Prop} {F : Coeff}
  {d k : ℕ} {Q K t z u ρ : ℝ}

theorem cost_endpoints (hk : 0 < k) (hK : 0 < K) (hρ : 0 < ρ)
    (bounds : ∀ d, 0 < d → ∀ z, 0 ≤ z → z ≤ ρ →
      price F L d (K*z) ≤ Q - optimum F E (k*d) z ∧
      Q - optimum F E (k*d) z ≤ price F L d (z/K)) :
    (∀ d, 0 < d → Q - optimum F E (k*d) 0 = price F L d 0) ∧
    Q - strict F E = best F L 0 ∧ Q - soft F E = limiting F L ∧
    soft F E - strict F E = best F L 0 - limiting F L := by
  have he (d : ℕ) (hd : 0 < d) : Q - optimum F E (k*d) 0 = price F L d 0 := by
    obtain ⟨h₁,h₂⟩ := bounds d hd 0 le_rfl hρ.le
    rw [mul_zero] at h₁
    rw [zero_div] at h₂
    exact le_antisymm h₂ h₁
  have hs := zero_reading hk he
  have hl : Q - soft F E = limiting F L :=
    le_antisymm (build_limiting hk hK hρ fun z hz hu d hd => (bounds d hd z hz hu).2)
      (read_limiting hk hK hρ fun z hz hu d hd => (bounds d hd z hz hu).1)
  exact ⟨he,hs,hl,by rw [← hs,← hl]; ring⟩

theorem cost_to_table (hk : 0 < k) (hd : 0 < d) (hz : 0 ≤ z)
    (build : Q - optimum F E (k*d) z ≤ price F L d t)
    {X : Table V d} (hx : Feasible F X) (hc : numerator L t X = 0) :
    Reaches F E z Q (k*d) := by
  have hb := build.trans (price_le L t hx)
  rw [hc,Nat.cast_zero,zero_div] at hb
  exact (reaches_iff (Nat.mul_pos hk hd) hz).mpr (sub_nonpos.mp hb)

theorem table_to_cost (hk : 0 < k) (hd : 0 < d) (hz : 0 ≤ z)
    (read : ∀ m, 0 < m → price F L m t ≤ Q - optimum F E (k*m) z) :
    optimum F E d z ≤ Q ∧ (Reaches F E z Q d →
      ∃ X : Table V d, Feasible F X ∧ numerator L t X = 0) := by
  have h := read_cost hk hz read hd
  refine ⟨sub_nonneg.mp ((price_nonneg _ _ _ _).trans h),fun full => ?_⟩
  obtain ⟨X,hx,he⟩ := price_attained F L d t
  have hp := le_antisymm (h.trans (sub_nonpos.mpr ((reaches_iff hd hz).mp full)))
    (price_nonneg F L d t)
  rw [hp] at he
  exact ⟨X,hx,Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right
    (Nat.cast_ne_zero.mpr hd.ne'))⟩

theorem order_accounting {G : SimpleGraph W} (hK : 0 < K) (hρ : 0 < ρ)
    (bounds : ∀ d, 0 < d → ∀ z, 0 ≤ z → z ≤ ρ →
      price .complex L d (K*z) ≤ Q - optimum .complex G.Adj (11*d) z ∧
      Q - optimum .complex G.Adj (11*d) z ≤ price .complex L d (z/K))
    (ratRead : strict .rational G.Adj ≤ Q - best .rational L 0)
    (ratBuild : ∀ d, 0 < d →
      Q - optimum .rational G.Adj (88*d) 0 ≤ price .rational L d 0) :
    Readings G (Q - best .rational L 0) (Q - best .complex L 0) (Q - limiting .complex L) ∧
    ∀ d, 0 < d → ∀ z, 0 ≤ z → z ≤ ρ →
      optimum .complex G.Adj d z ≤ Q ∧
      (Reaches .complex G.Adj z Q d →
        ∃ X : Table V d, Feasible .complex X ∧ numerator L (K*z) X = 0) ∧
      (∀ X : Table V d, Feasible .complex X → numerator L (z/K) X = 0 →
        Reaches .complex G.Adj z Q (11*d)) := by
  have hk : 0 < (11:ℕ) := by decide
  obtain ⟨_,hs,hl,_⟩ := cost_endpoints hk hK hρ bounds
  have he : Q - strict .rational G.Adj ≤ best .rational L 0 :=
    build_bound (by decide : 0 < (88:ℕ)) le_rfl ratBuild
  refine ⟨⟨le_antisymm ratRead (sub_le_comm.mp he),by rw [← hs,sub_sub_cancel],
    by rw [← hl,sub_sub_cancel]⟩,?_⟩
  intro d hd z hz hu
  obtain ⟨h₁,h₂⟩ := table_to_cost hk hd hz fun m hm => (bounds m hm z hz hu).1
  exact ⟨h₁,h₂,fun _ hx hc => cost_to_table hk hd hz (bounds d hd z hz hu).2 hx hc⟩

end BoundaryDomains.Program
