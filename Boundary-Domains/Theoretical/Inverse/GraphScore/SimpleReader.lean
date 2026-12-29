import Statement.Inverse.Compiler.MarkData
import Theoretical.Inverse.Axes.LayoutSlot
import Theoretical.Inverse.Axes.LayoutOrder

/-! # No identification of adjacent answers inside a shared layout -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {R K : Type}

theorem prompt_ne (k : Contact) (h : k ∈ contacts) : k.row ≠ k.column := by
  simp only [contacts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem block_injective (s : Prompt) : Function.Injective (Reader.block s) := by
  rintro (a|i) (b|j) h <;> simp_all [Reader.block]

theorem reader_no_loop (x : Reader.Vertex) : ¬Reader.edge x x := by
  rintro (⟨p,i,j,hn,rfl,h⟩|⟨k,hk,s,t,u,rfl,h⟩)
  · exact hn (block_injective p h)
  · exact prompt_ne k hk (congrArg Prod.fst (Sum.inl.inj h))

theorem rail_injective (k : K) : Function.Injective (rail (R := R) k) := by
  exact fun _ _ e => congrArg Prod.snd (Sum.inl.inj e)

theorem Layout.classify (D : Layout R K) (r : R) (v : Reader.Vertex) :
    (∃ i, v = Reader.block .r₁ i ∧ D.atReader r v = rail (D.host r) ((D.pair r).place i)) ∨
    (∃ a : NewAnswer, v = .inl (a.1.val,a.2) ∧ D.atReader r v = arm r a) := by
  rcases v with ⟨q,a⟩|i
  · by_cases h : q = .r₁
    · subst q
      exact Or.inl ⟨.inl a,rfl,rfl⟩
    · exact Or.inr ⟨(⟨q,h⟩,a),rfl,combine_other (D.pair r) _ _ ⟨q,h⟩ a⟩
  · exact Or.inl ⟨.inr i,rfl,rfl⟩

theorem Layout.injective (D : Layout R K) (r : R) : Function.Injective (D.atReader r) := by
  intro x y h
  rcases D.classify r x with ⟨i,hi,hx⟩|⟨i,hi,hx⟩ <;>
    rcases D.classify r y with ⟨j,hj,hy⟩|⟨j,hj,hy⟩ <;> rw [hx,hy] at h
  · rw [hi,hj,place_injective _ (rail_injective _ h)]
  · contradiction
  · contradiction
  · have he : i = j := congrArg Prod.snd (Sum.inr.inj h)
    rw [hi,hj,he]

theorem Layout.no_loop (D : Layout R K) (x : Site R K) : ¬ D.edge x x := by
  rintro (⟨k,i,j,hn,rfl,h⟩|⟨r,a,b,hab,rfl,h⟩)
  · exact hn (rail_injective _ h)
  · have he := D.injective r h
    subst b
    exact reader_no_loop a hab

end BoundaryDomains.Compiler
