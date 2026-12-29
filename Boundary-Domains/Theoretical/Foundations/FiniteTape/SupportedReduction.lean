import Theoretical.Foundations.FiniteTape.PrunedOutput
import Statement.Foundations.FiniteTape.LetterReductions

/-! # All polynomial time reductions have witnesses whose internal stack alphabets are finite -/

noncomputable section
namespace BoundaryDomains.FiniteTape

open Turing TM2 Finset FiniteTest
open scoped Classical

variable {K Λ σ : Type} {Γ : K → Type} {s : Finset (Σ k, Γ k)} {k : K}
variable {A B : Type} {u : A → List Bool} {v : B → List Bool} {f : A → B}

theorem support (M : TM2ComputableInPolyTime u v f) :
    ∃ S : Finset (Σ i, M.tm.Γ i),
      (∀ x : M.tm.Γ M.tm.k₀, Sigma.mk M.tm.k₀ x ∈ S) ∧
      (∀ x : M.tm.Γ M.tm.k₁, Sigma.mk M.tm.k₁ x ∈ S) ∧
      ∀ a, @pushSet _ _ _ _ M.tm.σFin (M.tm.m a) ⊆ S := by
  let _ := M.tm.ΛFin
  let _ := M.tm.σFin
  let s := univ.image fun x => Sigma.mk M.tm.k₀ (M.inputAlphabet.symm x)
  let t := univ.image fun x => Sigma.mk M.tm.k₁ (M.outputAlphabet.symm x)
  refine ⟨s ∪ t ∪ univ.biUnion (fun a => pushSet (M.tm.m a)),?_,?_,?_⟩
  · intro x
    exact mem_union_left _ (mem_union_left _ (mem_image.mpr
      ⟨M.inputAlphabet x,mem_univ _,by simp⟩))
  · intro x
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨M.outputAlphabet x,mem_univ _,by simp⟩))
  · intro a x hx
    exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,hx⟩)

theorem finite_machine (M : TM2ComputableInPolyTime u v f) :
    ∃ N : TM2ComputableInPolyTime u v f, N.time = M.time ∧ ∀ i, Finite (N.tm.Γ i) := by
  obtain ⟨S,hi,ho,hp⟩ := support M
  refine ⟨{ tm := restrict M.tm S hp
            inputAlphabet := (io hi).trans M.inputAlphabet
            outputAlphabet := (io ho).trans M.outputAlphabet
            time := M.time
            outputsFun := ?_ },rfl,fun i => ?_⟩
  · intro a
    obtain ⟨⟨n,hn⟩,ht⟩ := M.outputsFun a
    refine ⟨⟨n,?_⟩,ht⟩
    change (flip bind (restrict M.tm S hp).step)^[n]
      (some (initList _ ((u a).map ((io hi).symm ∘ M.inputAlphabet.symm)))) =
      some (haltList _ ((v (f a)).map ((io ho).symm ∘ M.outputAlphabet.symm)))
    erw [← List.map_map (l:=u a),← List.map_map (l:=v (f a))]
    apply Option.map_injective (erase_injective (s:=S) (Λ:=M.tm.Λ) (σ:=M.tm.σ))
    erw [many_steps,Option.map_some,Option.map_some,erase_init,erase_halt]
    exact hn
  · let _ := enumerate S i
    exact Finite.of_fintype (Letter S i)

theorem step_iff (P Q : Problem) : StepReduction P Q ↔ Step P Q := by
  constructor
  · rintro ⟨ha,hb,g,⟨M⟩,hg⟩
    obtain ⟨N,_,hn⟩ := finite_machine M
    exact ⟨ha,hb,g,⟨N,hn⟩,hg⟩
  · rintro ⟨ha,hb,g,⟨M,_⟩,hg⟩
    exact ⟨ha,hb,g,⟨M⟩,hg⟩

theorem pipeline_iff (P Q : Problem) : Reduces P Q ↔ ReducesWithFiniteStacks P Q := by
  have he : StepReduction = Step := funext fun A => funext fun B => propext (step_iff A B)
  rw [Reduces,he,ReducesWithFiniteStacks]

end BoundaryDomains.FiniteTape
