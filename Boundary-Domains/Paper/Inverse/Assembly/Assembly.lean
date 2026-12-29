import Paper.Inverse.Assembly.Sum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # A finite assembly theorem for three actual graphs

The primitive graph constructions enter as input data. The disjoint sum,
its endpoints and the synchronized witness are constructed here.
-/

noncomputable section
namespace BoundaryDomains

open scoped ENat Classical
variable {V W U : Type*} [Fintype V] [Fintype W] [Fintype U]
  {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
  {E : V → V → Prop} {F : Coeff} {z a b c u v : ℝ} {d m n : ℕ}

theorem Reaches.exists_minimum (h : Reaches F E z a d) :
    ∃ m ≤ d, Minimum F E z a m := by
  classical
  have he : ∃ m, Reaches F E z a m := ⟨_,h⟩
  exact ⟨Nat.find he, Nat.find_min' he h, Nat.find_spec he, fun _ => Nat.find_min' he⟩

theorem Minimum.eq_cost (h : Minimum F E z a d) : cost F E z a = d := by
  refine le_antisymm h.hit.cost_le ?_
  unfold cost
  split
  · rename_i ex
    exact ENat.natCast_le_natCast.mpr (h.lower _ (Nat.find_spec ex))
  · exact le_top

theorem Minimum.unique (h : Minimum F E z a d) (g : Minimum F E z a m) : d = m :=
  le_antisymm (h.lower _ g.hit) (g.lower _ h.hit)

theorem Readings.add {q r s x y t : ℝ} (g : Readings G q r s) (h : Readings H x y t) :
    Readings (G ⊕g H) (q+x) (r+y) (s+t) :=
  ⟨by rw [strict_sum, g.arithmetic, h.arithmetic],
   by rw [strict_sum, g.analytic, h.analytic],
   by rw [soft_sum, g.limiting, h.limiting]⟩

theorem assemble_readings (g : Readings G (a-u) a a) (h : Readings H (b-v) (b-v) b)
    (k : Readings K c c c) :
    Readings ((G ⊕g H) ⊕g K) (a+b+c-u-v) (a+b+c-v) (a+b+c) := by
  have t := (g.add h).add k
  rwa [show a+b+c-u-v = (a-u)+(b-v)+c by ring, show a+b+c-v = a+(b-v)+c by ring]

/-- The exact set of usable orders is an intersection. -/
theorem assemble_full_iff (ha : envelope F G.Adj z ≤ a) (hb : envelope F H.Adj z ≤ b)
    (hc : envelope F K.Adj z ≤ c) (hz : 0 ≤ z) :
    Reaches F ((G ⊕g H) ⊕g K).Adj z (a+b+c) d ↔
    Reaches F G.Adj z a d ∧ Reaches F H.Adj z b d ∧ Reaches F K.Adj z c d := by
  have h : envelope F (G ⊕g H).Adj z ≤ a+b := by
    rw [envelope_sum _ _ _ hz]
    exact add_le_add ha hb
  rw [full_sum_iff h hc, full_sum_iff ha hb, and_assoc]

/-- No component can pay for another's deficit. LCM synchronizes actual
certificates, even when the minimum orders have different prime factors. -/
theorem assemble_cost (ha : envelope F G.Adj z ≤ a) (hb : envelope F H.Adj z ≤ b)
    (hc : envelope F K.Adj z ≤ c) (hz : 0 ≤ z)
    (ga : Minimum F G.Adj z a d) (gb : Minimum F H.Adj z b m) (gc : Minimum F K.Adj z c n) :
    ∃ D, Minimum F ((G ⊕g H) ⊕g K).Adj z (a+b+c) D ∧
      max (max d m) n ≤ D ∧ D ≤ Nat.lcm (Nat.lcm d m) n := by
  obtain ⟨D,hD,cert⟩ := (combine_lcm (combine_lcm ga.hit gb.hit) gc.hit).exists_minimum
  obtain ⟨ra,rb,rc⟩ := (assemble_full_iff ha hb hc hz).mp cert.hit
  exact ⟨D,cert,max_le (max_le (ga.lower _ ra) (gb.lower _ rb)) (gc.lower _ rc),hD⟩

theorem assemble_log (ha : envelope F G.Adj z ≤ a) (hb : envelope F H.Adj z ≤ b)
    (hc : envelope F K.Adj z ≤ c) (hz : 0 ≤ z)
    (ga : Minimum F G.Adj z a d) (gb : Minimum F H.Adj z b m) (gc : Minimum F K.Adj z c n) :
    ∃ D, Minimum F ((G ⊕g H) ⊕g K).Adj z (a+b+c) D ∧
      Real.log n ≤ Real.log D ∧ Real.log D ≤ Real.log d + Real.log m + Real.log n := by
  obtain ⟨D,hD,hl,hu⟩ := assemble_cost ha hb hc hz ga gb gc
  have hd := ga.hit.1
  have hm := gb.hit.1
  have hn := gc.hit.1
  have hlo : n ≤ D := (le_max_right _ _).trans hl
  have hhi : D ≤ d*m*n := hu.trans (Nat.le_of_dvd (by positivity)
    (Nat.lcm_dvd (dvd_mul_of_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _)
      (dvd_mul_left _ _)) _) (dvd_mul_left _ _)))
  have hp := hD.hit.1
  refine ⟨D,hD, Real.log_le_log (by positivity) (by exact_mod_cast hlo), ?_⟩
  rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hhi)

/-- Quantitative form of dominance by the third component. -/
theorem dominant_component {L R t : ℝ}
    (ha : envelope F G.Adj z ≤ a) (hb : envelope F H.Adj z ≤ b)
    (hc : envelope F K.Adj z ≤ c) (hz : 0 ≤ z)
    (ga : Minimum F G.Adj z a d) (gb : Minimum F H.Adj z b m) (gc : Minimum F K.Adj z c n)
    (sa : Real.log d ≤ R*t) (sb : Real.log m ≤ R*t)
    (sc : L*t ≤ Real.log n) (tc : Real.log n ≤ R*t) :
    ∃ D, Minimum F ((G ⊕g H) ⊕g K).Adj z (a+b+c) D ∧
      L*t ≤ Real.log D ∧ Real.log D ≤ 3*R*t := by
  obtain ⟨D,hD,hl,hu⟩ := assemble_log ha hb hc hz ga gb gc
  exact ⟨D,hD,sc.trans hl,by linarith⟩

end BoundaryDomains
