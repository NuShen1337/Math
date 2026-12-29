import Theoretical.Inverse.SeriesDegrees.PositiveList

/-! # Extending an evaluator from the list to every graph -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Controller Finset

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

theorem uniform_graphs (hl : Run Zero L)
    (hc : ∀ G : Graph, 0 < G.n → ∃ i, L i = G) {u : Graph → ℝ}
    (he : ∀ G, 0 ≤ u G ∧ u G ≤ G.n)
    (hm : Measures X (fun i => u (L i))) : Measures X u := by
  obtain ⟨g,hg,ht⟩ := locate_graph hl hc
  obtain ⟨r,hr,hv⟩ := hm.comp hg.lift
  have h₀ : Computes X (fun p : Graph × ℕ => p.1.n = 0) :=
    Run.fst.order.neqNat (.const 0)
  refine ⟨_,h₀.ite (.const 0) hr,fun G k => ?_⟩
  by_cases hz : G.n = 0
  · have hd := (he G).2
    rw [hz,Nat.cast_zero] at hd
    have h := le_antisymm hd (he G).1
    simp [hz,h]
  · have h := hv G k
    dsimp only at h
    rw [ht G (Nat.pos_of_ne_zero hz)] at h
    simpa [hz] using h

end BoundaryDomains.Effective
