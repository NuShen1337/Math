import Statement.Foundations.RefineCuts.RationalAxis
import Paper.Foundations.Resources.Queries

/-! # Witness quantifiers for the arithmetic gap -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable (T : Graph) (δ : ℝ)

theorem Graph.arithmetic_ge : δ ≤ T.u ↔
    ∀ b : ℕ, 0 < b → ∀ P : Table (Fin T.n) b, Fits .rational T.G.Adj 0 P →
      ∀ j : ℕ, ∃ d : ℕ, 0 < d ∧ score P + δ - dyadic j < T.S d 0 := by
  unfold Graph.u Graph.A
  rw [arithmetic_gap_dyadic]
  constructor
  · intro h b hb P hp j
    obtain ⟨d,hd,hs⟩ := h b hb j
    exact ⟨d,hd,lt_of_le_of_lt
      (sub_le_sub (add_le_add hp.le_optimum le_rfl) le_rfl) hs⟩
  · intro h b hb j
    obtain ⟨P,hp,he⟩ := optimum_attained .rational T.G.Adj b le_rfl
    rw [← he]
    exact h b hb P hp j

theorem Graph.arithmetic_le : T.u ≤ δ ↔
    ∀ d : ℕ, 0 < d → ∀ j : ℕ, ∃ b : ℕ, 0 < b ∧
      ∃ P : Table (Fin T.n) b, Fits .rational T.G.Adj 0 P ∧
        T.S d 0 - δ - dyadic j < score P := by
  have e : T.u ≤ δ ↔ -δ ≤ strict .rational T.G.Adj - strict .complex T.G.Adj := by
    unfold Graph.u Graph.A
    constructor <;> intro h <;> linarith
  rw [e,arithmetic_gap_dyadic]
  constructor
  · intro h d hd j
    obtain ⟨b,hb,hs⟩ := h d hd j
    obtain ⟨P,hp,he⟩ := optimum_attained .rational T.G.Adj b le_rfl
    refine ⟨b,hb,P,hp,?_⟩
    rw [he,sub_eq_add_neg (T.S d 0)]
    exact hs
  · intro h d hd j
    obtain ⟨b,hb,P,hp,hs⟩ := h d hd j
    exact ⟨b,hb,by simpa only [Graph.S,sub_eq_add_neg] using hs.trans_le hp.le_optimum⟩

end BoundaryDomains.Effective
