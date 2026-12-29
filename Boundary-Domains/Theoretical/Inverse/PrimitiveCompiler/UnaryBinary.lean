import Theoretical.Inverse.PrimitiveCompiler.UseEvaluator

/-! # Input registers for unary and binary computations -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open List.Vector
variable {σ : Fin n → ℕ} {x : Args n} {f : Args n → ℕ}

theorem unary {g : ℕ → ℕ} (hg : Computable g) (hi : i<r) :
    ∃ p, ∀ s, ∃ t, Does p s t ∧ Keeps r s t ∧ t r=g (s i) := by
  have hf : Computable (fun v : Args 1 => g v.head) := hg.comp Computable.vector_head
  obtain ⟨p,hp⟩ := of_computable hf r (fun _ => i) (fun _ => hi)
  refine ⟨p,fun s => ?_⟩
  have he : Loaded (n:=1) (fun _ => i) s (s i ::ᵥ nil) := by
    intro a
    rw [Subsingleton.elim a 0,get_cons_zero]
  simpa only [head_cons] using hp _ _ he

theorem binary {g : ℕ × ℕ → ℕ} (hg : Computable g) (hi : i<r) (hj : j<r) :
    ∃ p, ∀ s, ∃ t, Does p s t ∧ Keeps r s t ∧ t r=g (s i,s j) := by
  have hf : Computable (fun v : Args 2 => g (v.head,v.tail.head)) :=
    hg.comp (Computable.vector_head.pair (Computable.vector_head.comp Computable.vector_tail))
  let a : Fin 2 → ℕ := Fin.cases i (fun _ => j)
  have hb : Below a r := by
    intro z
    cases z using Fin.cases
    · exact hi
    · exact hj
  obtain ⟨p,hp⟩ := of_computable hf _ _ hb
  refine ⟨p,fun s => ?_⟩
  have he : Loaded a s (s i ::ᵥ s j ::ᵥ nil) := by
    intro z
    cases z using Fin.cases with
    | zero => rw [get_cons_zero]; rfl
    | succ z => rw [get_cons_succ,Subsingleton.elim z 0,get_cons_zero]; rfl
  simpa only [head_cons,tail_cons] using hp _ _ he

end BoundaryDomains.Counter
