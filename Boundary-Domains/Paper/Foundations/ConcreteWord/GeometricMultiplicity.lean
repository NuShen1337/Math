import Paper.Foundations.Groups.RootWord

/-! # Both geometric multiplicity estimates for every word in the same assignment -/

noncomputable section
namespace BoundaryDomains.RootTable

open Forms RankCost LocalRepair Matrix Module
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

variable {d : ℕ} {T U V : Table d}

theorem multiplicity_bound {W : Sq d} {k : ℕ} (h : ExpansionBound W k)
    {a : ℂ} (ha : 3/2 ≤ ‖a‖) :
    finrank ℂ (shifted a W).mulVecLin.ker ≤ k := by
  have ht := h (RingEquiv.refl ℂ) a ha
  have he : (RingEquiv.refl ℂ).toRingHom.mapMatrix W = W := by ext; rfl
  rw [he] at ht
  have hh : (shifted a W).rank + finrank ℂ (shifted a W).mulVecLin.ker = d := by
    simpa [Matrix.rank] using (shifted a W).mulVecLin.finrank_range_add_finrank_ker
  omega

theorem multiplicity_min {k l R N : ℕ} (hn : 0 < N)
    (h₁ : k ≤ l * R) (h₂ : k ≤ 242 * l * R / N) :
    (k:ℝ) ≤ l * min (R:ℝ) (242*R/N) := by
  rw [mul_min_of_nonneg _ _ (by positivity : (0:ℝ) ≤ l)]
  refine le_min (by exact_mod_cast h₁) ?_
  rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < N)]
  have ht := (Nat.le_div_iff_mul_le hn).mp h₂
  rw [← mul_assoc,mul_comm (l:ℝ) 242]
  exact_mod_cast ht

theorem geometric_multiplicity [NeZero d] {ι : Type*}
    (h : Links T U V) (hT : T 1 = 1) (hU : U 1 = 1) (hV : V 1 = 1)
    {D : ι → Sq d} (hd : Alphabet T U V D) (w : List ι) (hw : 1 ≤ w.length)
    {a : ℂ} (ha : 3/2 ≤ ‖a‖) :
    (finrank ℂ (shifted a (w.map D).prod).mulVecLin.ker : ℝ) ≤
      wordConstant w.length * min (errorSum T U V:ℝ)
        (242*errorSum T U V/Fintype.card (LocalTable Order)) := by
  have hg : 2 ≤ Fintype.card (LocalTable Order) := by
    rw [table_count]
    unfold Order characteristic
    decide
  have h₁ := (central_pair (p := Order)).direct_expansion characteristic_prime root_count
    characteristic_bound h.1 h.2.1 h.2.2 hT hU hV hd w hw
  have h₂ := (central_pair (p := Order)).uniform_expansion characteristic_prime root_count
    characteristic_bound h.1 h.2.1 h.2.2 (letter Order) forty_generators mark_count.le hg hd w hw
  exact multiplicity_min Fintype.card_pos (multiplicity_bound h₁ ha) (multiplicity_bound h₂ ha)

end BoundaryDomains.RootTable
