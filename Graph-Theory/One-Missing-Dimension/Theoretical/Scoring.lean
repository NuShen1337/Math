import Theoretical.TestSpaces

/-! Strict loss at positive deficit, saturation at zero deficit, and an exact unweighted optimum. -/

noncomputable section
namespace Fifteen
open Module Submodule LinearMap
open scoped InnerProductSpace ComplexConjugate Classical
open PackingToRank (Space)

variable {E D F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

open PackingToRank (packingRank dim_space)

variable {X I : Type} [Fintype I] (P : I → Formula X)

theorem minimum (d : ℕ) : IsLeast (costs P d) (sInf (costs P d)) := by
  have h : (costs P d).Nonempty := ⟨_,fun _ => ident (Space d),rfl⟩
  exact ⟨Nat.sInf_mem h,fun _ => Nat.sInf_le⟩

variable [Fintype X] {P} {Y : Assignment P E} {B : ℕ}

namespace Assignment

omit [FiniteDimensional ℂ E] in
theorem stub_score (Y : Assignment P E) :
    (∑ s, finrank ℂ (Y.entry (stubLabel P s))) = Y.controls := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  rfl

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ D] [Fintype X] in
theorem sum_charges (Y : Assignment P E) (U : X → Iso D) {a}
    (h : ∀ i, finrank ℂ (Y.data i) + rk ((P i).residual U) ≤ a) :
    Y.dataScore + cost P U ≤ weights P * a := by
  unfold dataScore cost weights
  rw [← Finset.sum_add_distrib,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by rw [← mul_add]; exact Nat.mul_le_mul_left _ (h i)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ D] [Fintype X] in
theorem sum_exact (Y : Assignment P E) (U : X → Iso D) {a}
    (h : ∀ i, finrank ℂ (Y.data i) + rk ((P i).residual U) = a) :
    Y.dataScore + cost P U = weights P * a := by
  unfold dataScore cost weights
  rw [← Finset.sum_add_distrib,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_add,h i]

theorem penalized (h : Y.Valid) (he : finrank ℂ E = 15 * finrank ℂ D)
    (hB : 15 * weights P * 114179 ≤ B) :
    ∃ U : X → Iso D, Y.score B + 15 * cost P U + (B - 15 * weights P * 114179) * Y.gap ≤
      15 * (Q P B * finrank ℂ D) := by
  obtain ⟨U,hu⟩ := common_tuple h he
  have hs := Y.sum_charges U hu
  have hg := Y.account h
  rw [he] at hg
  refine ⟨U, ?_⟩
  calc
    _ = B * Y.controls + 15*(Y.dataScore + cost P U) +
        (B-15*weights P*114179)*Y.gap := by unfold score; ring
    _ ≤ B * Y.controls + 15*(weights P * (finrank ℂ D + 114179*Y.gap)) +
        (B-15*weights P*114179)*Y.gap :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hs) _) _
    _ = B * Y.controls + 15 * weights P * finrank ℂ D +
        ((B-15*weights P*114179) + 15*weights P*114179)*Y.gap := by ring
    _ = B * (Y.controls + Y.gap) + 15 * weights P * finrank ℂ D := by
      rw [Nat.sub_add_cancel hB]; ring
    _ = _ := by rw [hg]; unfold Q; ring

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ D] in
theorem saturated (Y : Assignment P E) (U : X → Iso D)
    (hc : ∀ s, finrank ℂ (Y.entry (stubLabel P s)) = finrank ℂ D)
    (hd : ∀ i, finrank ℂ (Y.data i) + rk ((P i).residual U) = finrank ℂ D) :
    Y.score B + 15 * cost P U = 15 * (Q P B * finrank ℂ D) := by
  rw [score,add_assoc,← mul_add,Y.sum_exact U hd,← Y.stub_score,
    Finset.sum_congr rfl (fun s _ => hc s),Finset.sum_const,Finset.card_univ,smul_eq_mul,stubs_card]
  unfold Q
  ring

end Assignment

theorem weighted_lower (P : I → Formula X) (B d : ℕ) (U : X → Iso (Space d)) :
    ∃ Y : Assignment P (Space (15*d)), Y.Valid ∧ Y.score B + 15 * cost P U = 15 * (Q P B * d) := by
  have he : finrank ℂ (Space (15*d)) = 15 * finrank ℂ (Space d) := by simp
  obtain ⟨L⟩ := fresh_frame he
  obtain ⟨Y,hy,hc,hd⟩ := Frame.realize P U he L
  exact ⟨Y,hy,by simpa using Y.saturated (B := B) U hc hd⟩

theorem ceiling_of_valid {d k : ℕ} (hB : 15 * weights P * 114179 < B)
    (hk : IsLeast (costs P d) k) {Y : Assignment P (Space (15*d))} (h : Y.Valid) :
    Y.score B + 15*k + (B - 15 * weights P * 114179) * Y.gap ≤ 15 * (Q P B * d) := by
  obtain ⟨U,hu⟩ := Assignment.penalized h
    (show finrank ℂ (Space (15*d)) = 15 * finrank ℂ (Space d) by simp) hB.le
  rw [dim_space] at hu
  have : k ≤ cost P U := hk.2 ⟨U,rfl⟩
  omega

theorem strict_charge {d k : ℕ} (hB : 15 * weights P * 114179 < B)
    (hk : IsLeast (costs P d) k) {Y : Assignment P (Space (15*d))} (h : Y.Valid)
    (hg : 0 < Y.gap) : Y.score B + 15*k < 15 * (Q P B * d) := by
  have := ceiling_of_valid hB hk h
  have := Nat.mul_pos (Nat.sub_pos_of_lt hB) hg
  omega

theorem compile {d k : ℕ} (hB : 15 * weights P * 114179 < B) (hk : IsLeast (costs P d) k) :
    packingRank (graph P B) (15*d) + 15*k = 15 * (Q P B * d) := by
  apply le_antisymm
  · obtain ⟨Y,hy,hs⟩ := (weighted_iff P (m := 15*d) (B := B)).mp (le_refl _)
    have := ceiling_of_valid hB hk hy
    omega
  · obtain ⟨U,hu⟩ := hk.1
    obtain ⟨Y,hy,hs⟩ := weighted_lower P B d U
    have := (weighted_iff P (m := 15*d) (B := B)).mpr ⟨Y,hy,le_refl _⟩
    omega

end Fifteen
end
