import Statement.Inverse.SeriesGraph.OneSeries

/-! # The tail beginning at any physical payment time -/

noncomputable section
namespace BoundaryDomains.Controller

open Finset Effective
open scoped Classical

theorem OneSeries.after_date {V : Type} [Fintype V] {U : SimpleGraph V} {m : ℕ} {ρ : ℚ}
    {T : ℕ → ℕ} {L : ℕ → Graph} (h : OneSeries U m ρ T L)
    (χ : Graph → ℝ) (hχ : ∀ i, 0 ≤ χ (L i) ∧ χ (L i) ≤ (L i).n) (k : ℕ) :
    (∑' i : {i // k ≤ T i}, paymentWeight ρ T L i.val * χ (L i.val)) ≤ (1/2:ℝ)^k := by
  have hv : ∃ n, k ≤ T n := ⟨k,h.dates.id_le k⟩
  let n := Nat.find hv
  have h₀ : k ≤ T n := Nat.find_spec hv
  let e : ℕ ≃ {i // k ≤ T i} :=
    { toFun := fun j => ⟨j+n,h₀.trans (h.dates.monotone (Nat.le_add_left _ _))⟩
      invFun := fun i => i.val-n
      left_inv := fun j => Nat.add_sub_cancel j n
      right_inv := fun i => Subtype.ext (Nat.sub_add_cancel (Nat.find_min' hv i.property)) }
  rw [← e.tsum_eq]
  exact h.tail χ hχ n k h₀

end BoundaryDomains.Controller
