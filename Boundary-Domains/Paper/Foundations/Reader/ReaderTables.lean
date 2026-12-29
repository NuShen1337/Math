import Paper.Foundations.Reader.SharedCorner

/-! # Exact reading and extension on the finite graph -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {K A B C P Q U : Square d}
variable {R S : Question d} {c e : Cell} {g : Grid d}
variable {Z : Answer → Block ℂ d m}

theorem extends_full {Y : Table (Fin 7) d} (hy : Clique Y) (h : Complete (corner Y) g)
    (p : Prompt) : totalRank (extend g Y ∘ block p) = d := by
  rw [(extended_clique hy h p).full_iff,Fintype.sum_sum_type]
  change (∑ i, g.answers p i) + (∑ j, Y j) = 1
  rw [sum_answers,(h.at_prompt p).full,corner,sub_add_cancel]

theorem extends_fits {Y : Table (Fin 7) d} (hy : Clique Y) (h : Complete (corner Y) g) :
    Fits .complex edge 0 (extend g Y) := by
  refine ⟨?_,fun _ _ _ => trivial,?_⟩
  · rintro (⟨p,a⟩|i)
    · exact (h.at_prompt p).proj a
    · exact hy.proj i
  · intro x y hxy
    apply norm_le_zero_iff.mpr
    rcases hxy with ⟨p,i,j,hij,rfl,rfl⟩|⟨k,hk,s,t,u,rfl,rfl⟩
    · exact (extended_clique hy h p).orth _ _ hij
    · exact h.contact k hk s t u

theorem reader_read {T : Table Vertex d} {F : Coeff} (h : Fits F edge 0 T)
    (hf : ∀ p, totalRank (T ∘ block p) = d) :
    let P := T (.inl (.r₁,false,false))
    let Q := T (.inl (.r₁,true,false))
    P.rank = Q.rank ∧ ∃ U : Square d, AxisMap P Q U ∧
      ∀ s, T (.inl (.c₂,false,s)) = graph P Q U s := by
  have hr := exact_read (read_full h hf)
  simp only [loadGrid] at hr
  exact hr

theorem reader_extend (T : Table Slot d) (h : Clique T) (hf : totalRank T = d)
    (he : ∀ a, (T (.inl a)).rank = m)
    (hu : AxisMap (T (.inl (false,false))) (T (.inl (true,false))) U) :
    ∃ W : Table Vertex d, Fits .complex edge 0 W ∧ W ∘ block .r₁ = T ∧
      (∀ p, totalRank (W ∘ block p) = d) ∧ ∀ s,
      W (.inl (.c₂,false,s)) = graph (T (.inl (false,false))) (T (.inl (true,false))) U s := by
  obtain ⟨g,hg,hq,ho⟩ := realize (active_full T h hf) he hu
  exact ⟨extend g (T ∘ Sum.inr),extends_fits (spares h) hg,
    funext (by rintro (a|i); exact congrFun hq a; rfl),extends_full (spares h) hg,ho⟩

theorem reader_size : Fintype.card Slot = 11 ∧ Fintype.card Vertex = 31 := by
  have hp : Fintype.card Prompt = 6 := by decide
  simp [Vertex,Slot,Answer,Fintype.card_sum,Fintype.card_prod,hp]

end BoundaryDomains.Reader
