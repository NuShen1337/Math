import Statement.Foundations.FiniteTape.StackLetters

/-! # Restricting the alphabets without changing control or stack indices -/

noncomputable section
namespace BoundaryDomains.FiniteTape

open Turing TM2 Finset FiniteTest
open scoped Classical

variable {K Λ σ : Type} {Γ : K → Type} {s : Finset (Σ k, Γ k)} {k : K}
variable {A B : Type} {u : A → List Bool} {v : B → List Bool} {f : A → B}

abbrev enumerate (s : Finset (Σ k, Γ k)) (k : K) : Fintype (Letter s k) :=
  Fintype.ofInjective (fun x : Letter s k => (⟨Sigma.mk k x.val,x.property⟩ : ↥s))
    (fun _ _ h => Subtype.ext (sigma_mk_injective (congrArg Subtype.val h)))

def restrict (M : FinTM2) (s : Finset (Σ k, M.Γ k))
    (hp : ∀ a, @pushSet _ _ _ _ M.σFin (M.m a) ⊆ s) : FinTM2 where
  K := M.K
  kDecidableEq := M.kDecidableEq
  kFin := M.kFin
  k₀ := M.k₀
  k₁ := M.k₁
  Γ := Letter s
  Γk₀Fin := enumerate s M.k₀
  Λ := M.Λ
  main := M.main
  ΛFin := M.ΛFin
  σ := M.σ
  initialState := M.initialState
  σFin := M.σFin
  m := fun a => @narrow _ _ _ _ s M.σFin (M.m a) (hp a)

def io (h : ∀ x : Γ k, Sigma.mk k x ∈ s) : Letter s k ≃ Γ k where
  toFun := Subtype.val
  invFun := fun x => ⟨x,h x⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

end BoundaryDomains.FiniteTape
