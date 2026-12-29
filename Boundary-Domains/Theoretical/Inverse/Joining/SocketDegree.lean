import Statement.Inverse.Cubic.JoinedCubic

/-! # Counting the old neighbors and the new ports separately -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

variable [Fintype V] [Fintype W]

theorem socket_degree (G : SimpleGraph V) (J : SimpleGraph W) (p : W)
    (x : V) (hx : G.degree x ≤ 3) : (joinPorts G J p).degree (.inl x) = 3 := by
  let f : V → Completion G W := Sum.inl
  let g : Fin (3-G.degree x) → Completion G W := fun i => .inr (⟨x,i⟩,p)
  have eq : (joinPorts G J p).neighborFinset (.inl x) =
      (G.neighborFinset x).image f ∪ univ.image g := by
    ext y
    rw [mem_neighborFinset,mem_union,mem_image,mem_image]
    rcases y with y|⟨⟨v,i⟩,a⟩
    · simp [joinPorts,f,g]
    change (v = x ∧ a = p) ↔ _
    constructor
    · rintro ⟨rfl,rfl⟩
      exact .inr ⟨i,mem_univ _,rfl⟩
    rintro (⟨y,_,h⟩|⟨j,_,h⟩)
    · contradiction
    have h' := Sum.inr.inj h
    exact ⟨(congrArg (fun u : Socket G × W => u.1.1) h').symm,(congrArg Prod.snd h').symm⟩
  have hf : Function.Injective f := Sum.inl_injective
  have hg : Function.Injective g := by
    intro i j h
    simpa [g] using h
  have hd : Disjoint ((G.neighborFinset x).image f) (univ.image g) := by
    rw [Finset.disjoint_left]
    intro y ha hb
    obtain ⟨_,_,rfl⟩ := mem_image.mp ha
    obtain ⟨_,_,e⟩ := mem_image.mp hb
    contradiction
  rw [← card_neighborFinset_eq_degree,eq,card_union_of_disjoint hd,card_image_of_injective _ hf,
    card_image_of_injective _ hg,card_univ,Fintype.card_fin,card_neighborFinset_eq_degree]
  omega

end BoundaryDomains.Cubic
