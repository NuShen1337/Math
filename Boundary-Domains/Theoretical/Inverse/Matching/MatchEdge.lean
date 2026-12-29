import Theoretical.Inverse.Port.TubeIndex

/-! # Adjacency on the odd ring and a partial matching -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

variable {M N : Pairs n} {i j : Fin n} {p q : Site n}

theorem pair_eq {e f : Fin n × Fin n} :
    s(left e.1,right e.2) = s(left f.1,right f.2) ↔ e = f := by
  rw [Sym2.eq_iff,(left_injective n).eq_iff,(right_injective n).eq_iff]
  simp [distinct_sides,Prod.ext_iff]

theorem match_adj :
    (withPairs M).Adj p q ↔ (ringGraph n).Adj p q ∨
      ∃ e ∈ M, s(p,q) = s(left e.1,right e.2) := by
  rw [withPairs,sup_adj,fromRel_adj]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨_,⟨e,he,rfl,rfl⟩|⟨e,he,rfl,rfl⟩⟩
    · exact ⟨e,he,rfl⟩
    · exact ⟨e,he,Sym2.eq_swap ..⟩
  · rintro ⟨e,he,h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨distinct_sides _ _,Or.inl ⟨e,he,rfl,rfl⟩⟩
    · exact ⟨(distinct_sides _ _).symm,Or.inr ⟨e,he,rfl,rfl⟩⟩

theorem pair_edge (h : (i,j) ∈ M) : (withPairs M).Adj (left i) (right j) :=
  match_adj.mpr (Or.inr ⟨_,h,rfl⟩)

theorem ring_le (M : Pairs n) : ringGraph n ≤ withPairs M :=
  fun _ _ h =>
  match_adj.mpr (Or.inl h)

theorem pair_mono (h : M ⊆ N) : withPairs M ≤ withPairs N := by
  intro a b hh
  apply match_adj.mpr
  rcases match_adj.mp hh with hr|⟨e,he,hp⟩
  · exact Or.inl hr
  exact Or.inr ⟨e,h he,hp⟩

theorem pair_insert (M : Pairs n) (e : Fin n × Fin n) (a b : Site n)
    (h : (withPairs (insert e M)).Adj a b) :
    (withPairs M).Adj a b ∨ s(a,b) = s(left e.1,right e.2) := by
  rcases match_adj.mp h with hh|⟨f,hf,he⟩
  · exact Or.inl (ring_le M hh)
  rcases mem_insert.mp hf with rfl|hf
  · exact Or.inr he
  exact Or.inl (match_adj.mpr (Or.inr ⟨_,hf,he⟩))

end BoundaryDomains.Cubic
