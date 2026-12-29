import Statement.Foundations.FiniteTape.PrunedMachine

/-! # Erasing membership certificates commutes with every stack instruction -/

noncomputable section
namespace BoundaryDomains.FiniteTape

open Turing TM2 Finset FiniteTest
open scoped Classical

variable {K Λ σ : Type} {Γ : K → Type} {s : Finset (Σ k, Γ k)} {k : K}
variable {A B : Type} {u : A → List Bool} {v : B → List Bool} {f : A → B}

theorem forget_update [DecidableEq K] (S : ∀ i, List (Letter s i)) (w : List (Letter s k)) :
    forget (Function.update S k w) = Function.update (forget S) k (w.map Subtype.val) := by
  funext i
  by_cases h : i = k
  · subst i
    simp [forget]
  · simp [forget,Function.update_of_ne h]

theorem forget_injective : Function.Injective (forget (s:=s)) := by
  intro S T h
  funext i
  exact List.map_injective_iff.mpr Subtype.val_injective (congrFun h i)

theorem erase_injective : Function.Injective (erase (s:=s) (Λ:=Λ) (σ:=σ)) := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h
  simp only [erase,Cfg.mk.injEq] at h
  exact Cfg.mk.injEq _ _ _ _ _ _ |>.mpr ⟨h.1,h.2.1,forget_injective h.2.2⟩

theorem one_step [DecidableEq K] [Fintype σ] (q : Stmt Γ Λ σ) (h : pushSet q ⊆ s)
    (a : σ) (S : ∀ i, List (Letter s i)) :
    erase (stepAux (narrow q h) a S) = stepAux q a (forget S) := by
  induction q generalizing a S with
  | push i g q ih =>
    erw [narrow,stepAux,stepAux,ih,forget_update]
    rfl
  | pop i g q ih =>
    erw [narrow,stepAux.eq_3,stepAux.eq_3,ih,forget_update]
    simp only [forget,List.head?_map]
    cases S i <;> rfl
  | peek i g q ih =>
    erw [narrow,stepAux.eq_2,stepAux.eq_2,ih]
    simp only [forget,List.head?_map]
  | load g q ih => exact ih h _ _
  | branch g q r ih ir =>
    rw [narrow,stepAux,stepAux]
    cases g a <;> simp only [Bool.cond_false,Bool.cond_true,ih,ir]
  | goto g => rfl
  | halt => rfl

end BoundaryDomains.FiniteTape
