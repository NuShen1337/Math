import Statement.Foundations.FiniteDecision.Problems

/-! # A finite alphabet containing all possible push values -/

noncomputable section
namespace BoundaryDomains.FiniteTape

open Turing TM2 Finset FiniteTest
open scoped Classical

variable {K Λ σ : Type} {Γ : K → Type} {s : Finset (Σ k, Γ k)} {k : K}
variable {A B : Type} {u : A → List Bool} {v : B → List Bool} {f : A → B}

abbrev Letter (s : Finset (Σ k, Γ k)) (k : K) := {x : Γ k // Sigma.mk k x ∈ s}

def forget (S : ∀ k, List (Letter s k)) : ∀ k, List (Γ k) :=
  fun i => (S i).map Subtype.val

def erase (C : Cfg (Letter s) Λ σ) : Cfg Γ Λ σ :=
  ⟨C.l,C.var,forget C.stk⟩

def pushSet [Fintype σ] : Stmt Γ Λ σ → Finset (Σ k, Γ k)
  | .push i g q => (univ.image fun a => Sigma.mk i (g a)) ∪ pushSet q
  | .pop _ _ q | .peek _ _ q | .load _ q => pushSet q
  | .branch _ q r => pushSet q ∪ pushSet r
  | .goto _ | .halt => ∅

def narrow [Fintype σ] : (q : Stmt Γ Λ σ) → pushSet q ⊆ s → Stmt (Letter s) Λ σ
  | .push i g q,h => .push i
      (fun a => ⟨g a,h (mem_union_left _ (mem_image.mpr ⟨a,mem_univ _,rfl⟩))⟩)
      (narrow q (fun _ hx => h (mem_union_right _ hx)))
  | .pop i g q,h => .pop i (fun a o => g a (o.map Subtype.val)) (narrow q h)
  | .peek i g q,h => .peek i (fun a o => g a (o.map Subtype.val)) (narrow q h)
  | .load g q,h => .load g (narrow q h)
  | .branch g q r,h => .branch g
      (narrow q (fun _ hx => h (mem_union_left _ hx)))
      (narrow r (fun _ hx => h (mem_union_right _ hx)))
  | .goto g,_ => .goto g
  | .halt,_ => .halt

end BoundaryDomains.FiniteTape
