import Paper.PackingToRank
import Paper.Inverse.ContestSeries.ComplementaryGaps
import Theoretical.Foundations.OracleValues.ReadCuts
import Theoretical.Foundations.Oracle.Halting

/-! # Projective rank and the halting degree

An oracle for either endpoint of the transfer computes the other.
Only the existence statement uses the two external inputs of
Boundary Domains II, Theorem 28.1.
-/

noncomputable section
namespace PackingToRank
open BoundaryDomains BoundaryDomains.Effective

/-- Enumerate the two rational cuts of a positive reciprocal. -/
theorem reads_inv {X : Oracle} {x : ℝ} (hx : 0 < x) (h : Reads X x) :
    Reads X x⁻¹ := by
  have q : Run X (fun p : ℕ × ℚ => p.2) := Run.snd
  have f : Measures X (fun _ : ℕ × ℚ => x) := h.measure
  apply measure_cuts
  · apply (((q.qle (.const 0)).lists).or (f.lt q.qinv.measure)).ext
    rintro ⟨_,a⟩
    change (a ≤ 0 ∨ x < ((a⁻¹ : ℚ) : ℝ)) ↔ (a : ℝ) < x⁻¹
    rw [Rat.cast_inv]
    by_cases ha : 0 < a
    · rw [or_iff_right (not_le.mpr ha)]
      exact lt_inv_comm₀ hx (by exact_mod_cast ha)
    · have hv : (a : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt ha
      exact iff_of_true (.inl (le_of_not_gt ha)) (hv.trans_lt (inv_pos.mpr hx))
  · apply ((((Run.const (0:ℚ)).qlt q).lists).and (q.qinv.measure.lt f)).ext
    rintro ⟨_,a⟩
    change (0 < a ∧ ((a⁻¹ : ℚ) : ℝ) < x) ↔ x⁻¹ < (a : ℝ)
    rw [Rat.cast_inv]
    constructor
    · exact fun ⟨ha,hlt⟩ => (inv_lt_comm₀ (by exact_mod_cast ha) hx).mp hlt
    · intro hlt
      have ha := (inv_pos.mpr hx).trans hlt
      exact ⟨by exact_mod_cast ha, (inv_lt_comm₀ hx ha).mp hlt⟩

/-- Integer translation preserves the oracles that can read a real number. -/
theorem reads_add_nat (X : Oracle) (n : ℕ) (x : ℝ) :
    Reads X ((n : ℝ) + x) ↔ Reads X x := by
  have hn : Reads X (n : ℝ) := by
    simpa only [Rat.cast_natCast] using (show Reads X ((n : ℚ) : ℝ) from Measures.const n)
  constructor
  · intro h
    have e : Reads X ((n : ℝ) + x - n) := Measures.sub h hn
    simpa only [add_sub_cancel_left] using e
  · exact fun h => Measures.add hn h

/-- For every nonempty finite input the transfer preserves Turing degree. -/
theorem transfer_degree {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (X : Oracle) : Reads X (xiF (transfer G)) ↔ Reads X (packingNumber G) := by
  rw [xiF_transfer, reads_add_nat]
  have ha := packingNumber_pos G
  exact ⟨fun h => by simpa only [inv_inv] using reads_inv (inv_pos.mpr ha) h, reads_inv ha⟩

/-- With the same hypotheses as BD II, Theorem 28.1, one finite graph
has projective rank of degree 0'. The two denominators are bounded
away from zero, and the last clause rules out an ordinary algorithm. -/
theorem halting_rank (siegel : Factor.SiegelFourSquares) (games : MIPHalting) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (M : ℕ) (γ : ℝ),
      packingNumber G = M + 4 - γ ∧
      xiF (transfer G) = Fintype.card V + ((M : ℝ) + 4 - γ)⁻¹ ∧
      γ = M + 4 - (xiF (transfer G) - Fintype.card V)⁻¹ ∧
      1 ≤ (M : ℝ) + 4 - γ ∧
      (Fintype.card V : ℝ)⁻¹ ≤ xiF (transfer G) - Fintype.card V ∧
      (∀ X, Reads X γ ↔ Computes X Halt) ∧
      (∀ X, Reads X (xiF (transfer G)) ↔ Computes X Halt) ∧
      ¬ Reads Zero (xiF (transfer G)) := by
  obtain ⟨V, fv, G, M, γ, hc, _, _, _, he, _, hγ, _, hread⟩ :=
    Discount.complementary_gaps siegel games halting_list 0
  let : Nonempty V := hc.nonempty
  change packingNumber G = M + 4 - γ at he
  have hvalue : xiF (transfer G) = Fintype.card V + ((M : ℝ) + 4 - γ)⁻¹ := by
    rw [xiF_transfer, he]
  have hiff (X : Oracle) : Reads X (xiF (transfer G)) ↔ Computes X Halt := by
    rw [transfer_degree, he, add_sub_assoc, reads_add_nat]
    exact hread X
  refine ⟨V, fv, hc.nonempty, G, M, γ, he, hvalue, ?_, ?_, ?_, hγ.degree, hiff,
    fun h => no_decision ((hiff Zero).mp h)⟩
  · rw [hvalue, add_sub_cancel_left, inv_inv, sub_sub_cancel]
  · rw [← he]
    exact one_le_packingNumber G
  · rw [xiF_transfer, add_sub_cancel_left]
    exact (inv_le_inv₀ (by positivity) (packingNumber_pos G)).mpr (packingNumber_le_card G)

end PackingToRank
end
