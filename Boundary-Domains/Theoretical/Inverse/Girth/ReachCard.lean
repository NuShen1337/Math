import Statement.Inverse.Cubic.ReachBall

/-! # Counting the vertices reachable within a fixed number of steps -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

variable [Fintype V]

theorem mem_near : y ∈ near G x r ↔ ∃ p : G.Walk x y, p.length ≤ r := by
  simp [near]

theorem near_subset (G : SimpleGraph V) (x : V) (r : ℕ) :
    near G x (r+1) ⊆ insert x ((G.neighborFinset x).biUnion fun y => near G y r) := by
  intro a ha
  obtain ⟨p,hp⟩ := mem_near.mp ha
  cases p with
  | nil => exact mem_insert_self ..
  | @cons x y a he p =>
    exact mem_insert_of_mem (mem_biUnion.mpr
      ⟨y,(G.mem_neighborFinset ..).mpr he,mem_near.mpr ⟨p,by simpa using hp⟩⟩)

theorem near_card (h : ∀ x, G.degree x ≤ 3) (x : V) (r : ℕ) :
    (near G x r).card ≤ 4^r := by
  induction r generalizing x with
  | zero =>
    have hs : near G x 0 ⊆ {x} := by
      intro y hy
      obtain ⟨p,hp⟩ := mem_near.mp hy
      cases p with
      | nil => exact mem_singleton_self _
      | cons _ _ => simp at hp
    simpa using card_le_card hs
  | succ r ih =>
    apply (card_le_card (near_subset G x r)).trans
    apply (card_insert_le ..).trans
    have hh : ((G.neighborFinset x).biUnion fun y => near G y r).card ≤ 3*4^r := by
      apply card_biUnion_le.trans
      apply (sum_le_sum fun y _ => ih y).trans
      rw [sum_const,smul_eq_mul,card_neighborFinset_eq_degree]
      exact Nat.mul_le_mul_right _ (h x)
    rw [pow_succ]
    have hp : 0 < 4^r := pow_pos (by decide) _
    omega

theorem far_point (h : ∀ x, G.degree x ≤ 3) (x y : V)
    {f : Fin n → V} (hf : Function.Injective f) (hn : 2*4^r < n) :
    ∃ i, f i ∉ near G x r ∧ f i ∉ near G y r := by
  by_contra! he
  have hs : univ.image f ⊆ near G x r ∪ near G y r := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_union.mpr (or_iff_not_imp_left.mpr (he i))
  have hc := (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add (near_card h x r) (near_card h y r)))
  rw [card_image_of_injective _ hf,card_univ,Fintype.card_fin] at hc
  omega

end BoundaryDomains.Cubic
