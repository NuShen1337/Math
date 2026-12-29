import Paper.Inverse.Assembly.Assembly
import Paper.Inverse.Assembly.Period
import Theoretical.Foundations.Tables.Edge

/-! # Two tolerances, one integer threshold -/

noncomputable section
namespace BoundaryDomains

variable {V : Type*} [Fintype V] {E : V → V → Prop} {F : Coeff}
  {q d m : ℕ} {z ε C : ℝ}

theorem grid_reaches (he : 0 ≤ ε) (ht : d*ε < 1) :
    Reaches F E z (q-ε) d ↔ Reaches F E z q d := by
  constructor
  · rintro ⟨hd,P,hp,hs⟩
    exact ⟨hd,P,hp,grid_lock hd ht P hs⟩
  · exact fun h => h.relax le_rfl (sub_le_self _ he)

/-- Only a strictly smaller order must fit in the open grid interval. This
permits equality in the condition on the original minimum. -/
theorem no_saving (h : Minimum F E z q d) (he : 0 < ε) (ht : d*ε ≤ 1) :
    Minimum F E z (q-ε) d := by
  refine ⟨h.hit.relax le_rfl (sub_le_self _ he.le),fun m hm => ?_⟩
  by_contra! hlt
  have hm' : (m : ℝ)*ε < 1 :=
    (mul_lt_mul_of_pos_right (by exact_mod_cast hlt : (m : ℝ) < d) he).trans_le ht
  exact hlt.not_ge (h.lower m ((grid_reaches he.le hm').mp hm))

theorem two_tolerance_lower (h : Minimum F E z q d) (he : 0 < ε)
    (hm : Reaches F E z (q-ε) m) :
    min (1/ε) (d : ℝ) ≤ (m : ℝ) := by
  by_cases hl : (m : ℝ)*ε < 1
  · have hdm := h.lower m ((grid_reaches he.le hl).mp hm)
    exact (min_le_right _ _).trans (by exact_mod_cast hdm)
  · exact (min_le_left _ _).trans ((div_le_iff₀ he).mpr (le_of_not_gt hl))

/-- The short certificate and the full-score certificate can be unrelated,
but both must achieve the original window in the same coefficient field. -/
theorem two_tolerance (h : Minimum F E z q d) (he : 0 < ε)
    (approx : Reaches F E z (q-ε) m) (bound : (m : ℝ) ≤ C/ε) :
    ∃ D, Minimum F E z (q-ε) D ∧
      min (1/ε) (d : ℝ) ≤ (D : ℝ) ∧ (D : ℝ) ≤ min (C/ε) (d : ℝ) := by
  obtain ⟨D,hd,hD⟩ := approx.exists_minimum
  have hl := hD.lower d (h.hit.relax le_rfl (sub_le_self _ he.le))
  exact ⟨D,hD,two_tolerance_lower h he hD.hit,
    le_min (le_trans (by exact_mod_cast hd : (D : ℝ) ≤ m) bound) (by exact_mod_cast hl)⟩

/-- The least period has the universal property of the gcd of all usable
orders. No effectivity is asserted for the cutoff. -/
theorem period_gcd (hz : 0 ≤ z) (ex : ∃ d, Reaches F E z q d) :
    ∃ g : ℕ, 0 < g ∧ TailPeriod (deficit F E z q) g ∧
      (∀ p, TailPeriod (deficit F E z q) p → g ∣ p) ∧
      (∀ k : ℕ, k ∣ g ↔ ∀ m, Reaches F E z q m → k ∣ m) ∧
      ∃ N, ∀ d ≥ N, Reaches F E z q d ↔ g ∣ d := by
  obtain ⟨g,hg,hp,hmin,hdiv,N,ht⟩ := deficit_period hz ex
  refine ⟨g,hg,hp,hmin,fun k => ⟨fun hk m hm => hk.trans (hdiv m hm),?_⟩,N,ht⟩
  intro hk
  have hN : N ≤ g*N := by simpa using Nat.mul_le_mul_right N hg
  have hgN := hk (g*N) ((ht _ hN).mpr (dvd_mul_right _ _))
  have hgN' := hk (g*N+g) ((ht _ (by omega)).mpr (dvd_add (dvd_mul_right _ _) (dvd_refl _)))
  exact (Nat.dvd_add_iff_right hgN).mpr hgN'

end BoundaryDomains
