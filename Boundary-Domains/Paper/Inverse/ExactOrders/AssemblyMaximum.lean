import Paper.Inverse.Assembly.Tolerance

/-! # The attained maximum and the order of one assembly -/

noncomputable section
namespace BoundaryDomains

open scoped ENat Classical
variable {V W U : Type*} [Fintype V] [Fintype W] [Fintype U]
  {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
  {E : V → V → Prop} {F : Coeff} {z a b c u v ε : ℝ} {q d m n : ℕ}

theorem assemble_maximum (g : Readings G (a-u) a a) (h : Readings H (b-v) (b-v) b)
    (k : Readings K c c c) (ha : ∀ d, 0 < d → optimum F G.Adj d z ≤ a)
    (hb : ∀ d, 0 < d → optimum F H.Adj d z ≤ b) (hc : ∀ d, 0 < d → optimum F K.Adj d z ≤ c)
    (hz : 0 ≤ z) (ga : Minimum F G.Adj z a d) (gb : Minimum F H.Adj z b m)
    (gc : Minimum F K.Adj z c n) :
    let J := (G ⊕g H) ⊕g K
    Readings J (a+b+c-u-v) (a+b+c-v) (a+b+c) ∧
    IsGreatest (spectrum F J.Adj z) (a+b+c) ∧
    ∃ D, Minimum F J.Adj z (a+b+c) D ∧
      max (max d m) n ≤ D ∧ D ≤ Nat.lcm (Nat.lcm d m) n ∧
      Real.log n ≤ Real.log D ∧ Real.log D ≤ Real.log d + Real.log m + Real.log n := by
  have ua : envelope F G.Adj z ≤ a :=
    envelope_le hz (fun i hi _ hp => hp.le_optimum.trans (ha i hi))
  have ub : envelope F H.Adj z ≤ b :=
    envelope_le hz (fun i hi _ hp => hp.le_optimum.trans (hb i hi))
  have uc : envelope F K.Adj z ≤ c :=
    envelope_le hz (fun i hi _ hp => hp.le_optimum.trans (hc i hi))
  obtain ⟨D,hD,hl,hu⟩ := assemble_cost ua ub uc hz ga gb gc
  obtain ⟨M,hM,logs⟩ := assemble_log ua ub uc hz ga gb gc
  obtain rfl := hD.unique hM
  have top : envelope F ((G ⊕g H) ⊕g K).Adj z ≤ a+b+c := by
    rw [envelope_sum _ _ _ hz,envelope_sum _ _ _ hz]
    exact add_le_add (add_le_add ua ub) uc
  refine ⟨assemble_readings g h k,⟨?_,?_⟩,⟨_,hD,hl,hu,logs⟩⟩
  · obtain ⟨hd,P,hp,hs⟩ := hD.hit
    exact ⟨_,hd,P,hp,le_antisymm ((hp.le_envelope hd).trans top) hs⟩
  · rintro _ ⟨i,hi,P,hp,rfl⟩
    exact (hp.le_envelope hi).trans top

theorem slack_order (h : Minimum F E z q d) (he : 0 < ε) :
    ∃ D, Minimum F E z (q-ε) D ∧ min (1/ε) (d : ℝ) ≤ (D : ℝ) ∧ D ≤ d ∧
      (∀ (C : ℝ) (m : ℕ), Reaches F E z (q-ε) m → (m : ℝ) ≤ C/ε →
        (D : ℝ) ≤ min (C/ε) (d : ℝ)) ∧ (ε*d ≤ 1 → D = d) := by
  obtain ⟨D,hd,hD⟩ := (h.hit.relax le_rfl (sub_le_self _ he.le)).exists_minimum
  refine ⟨D,hD,two_tolerance_lower h he hD.hit,hd,?_,fun ht => hD.unique
    (no_saving h he (by rwa [mul_comm]))⟩
  intro C m hm hc
  exact le_min ((show (D : ℝ) ≤ m by exact_mod_cast hD.lower m hm).trans hc)
    (by exact_mod_cast hd)

end BoundaryDomains
