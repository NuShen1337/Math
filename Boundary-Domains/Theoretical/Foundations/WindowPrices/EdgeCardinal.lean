import Theoretical.Foundations.SingleCharge.EdgeOrientation

/-! # An orientation counts each undirected edge once -/

noncomputable section
namespace BoundaryDomains.Pricing

open Matrix Filter Topology Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {E : V → V → Prop} {d : ℕ}

theorem oriented_card (he : ∀ x y, G.Adj x y ↔ E x y ∨ E y x)
    (ha : ∀ x y, E x y → ¬ E y x) :
    (univ.filter fun p : V × V => E p.1 p.2).card = Nat.card G.edgeSet := by
  let f : {p : V × V // E p.1 p.2} → G.edgeSet :=
    fun p => ⟨s(p.val.1,p.val.2), (G.mem_edgeSet).mpr ((he _ _).mpr (.inl p.property))⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨u,v⟩,huv⟩ ⟨⟨x,y⟩,hxy⟩ h
      have e : s(u,v) = s(x,y) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact (ha u v huv hxy).elim
    · rintro ⟨e,he'⟩
      induction e using Sym2.inductionOn with
      | _ u v =>
        rcases (he u v).mp (G.mem_edgeSet.mp he') with h|h
        · exact ⟨⟨(u,v),h⟩,rfl⟩
        · exact ⟨⟨(v,u),h⟩,Subtype.ext Sym2.eq_swap⟩
  rw [← Fintype.card_subtype (fun p : V × V => E p.1 p.2),← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.ofBijective f hf)

end BoundaryDomains.Pricing
