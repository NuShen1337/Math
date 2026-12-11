import Theoretical.Hierarchy.Toda.TodaClockModel
import Mathlib.Data.Finset.Union

namespace NPOracle.TodaExistential.Timed.FiniteControl

open Turing StateTransition BoundedTM2

/- The underlying TM2 convention allows arbitrary work alphabets. A
fixed instruction can push only finitely many symbols, since it reads
a finite register. The input and output codes are included as well. -/
noncomputable section
open scoped Classical

variable {K Λ σ : Type} {Γ : K → Type} [Fintype σ]

def pushes : TM2.Stmt Γ Λ σ → Finset (Sigma Γ)
  | .push k f s => (Finset.univ.image fun r => ⟨k,f r⟩) ∪ pushes s
  | .peek _ _ s | .pop _ _ s | .load _ s => pushes s
  | .branch _ a b => pushes a ∪ pushes b
  | .goto _ | .halt => ∅

abbrev Symbol (P : Finset (Sigma Γ)) (k : K) := {x : Γ k // Sigma.mk k x ∈ P}

def encode (P : Finset (Sigma Γ)) :
    (s : TM2.Stmt Γ Λ σ) → pushes s ⊆ P → TM2.Stmt (Symbol P) Λ σ
  | .push k f s, h =>
    .push k (fun r => ⟨f r,h (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨r,Finset.mem_univ _,rfl⟩))⟩) (encode P s (Finset.subset_union_right.trans h))
  | .peek k f s, h => .peek k (fun r x => f r (x.map Subtype.val)) (encode P s h)
  | .pop k f s, h => .pop k (fun r x => f r (x.map Subtype.val)) (encode P s h)
  | .load f s, h => .load f (encode P s h)
  | .branch f a b, h => .branch f (encode P a (Finset.subset_union_left.trans h))
      (encode P b (Finset.subset_union_right.trans h))
  | .goto f, _ => .goto f
  | .halt, _ => .halt

def erase {P : Finset (Sigma Γ)} (c : TM2.Cfg (Symbol P) Λ σ) : TM2.Cfg Γ Λ σ :=
  ⟨c.l,c.var,fun k => (c.stk k).map Subtype.val⟩

@[instance_reducible] def enumeration (X : Type) [Fintype X] : Enumeration X :=
  ⟨Finset.univ.toList,fun _ => Finset.mem_toList.mpr (Finset.mem_univ _)⟩

variable (M : FinTM2) (input : M.Γ M.k₀ ≃ Bool) (output : M.Γ M.k₁ ≃ Bool)

attribute [local instance] FinTM2.σFin FinTM2.ΛFin FinTM2.kFin

def pool : Finset (Sigma M.Γ) :=
  (Finset.univ.biUnion fun l => pushes (M.m l)) ∪
    ((Finset.univ.image fun b => ⟨M.k₀,input.symm b⟩) ∪
      (Finset.univ.image fun b => ⟨M.k₁,output.symm b⟩))

def binary {P : Finset (Sigma Γ)} {k : K} (e : Γ k ≃ Bool)
    (h : ∀ b, Sigma.mk k (e.symm b) ∈ P) : Symbol P k ≃ Bool where
  toFun x := e x.val
  invFun b := ⟨e.symm b,h b⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := e.apply_symm_apply _

@[instance_reducible] def alphabetFinite (P : Finset (Sigma Γ)) (k : K) : Fintype (Symbol P k) :=
  Fintype.ofInjective (fun x : Symbol P k => (⟨⟨k,x.val⟩,x.property⟩ : ↥P))
    (by intro x y e; exact Subtype.ext (by simpa using congrArg Subtype.val e))

def restrict : Verifier where
  tm := {
    K := M.K
    k₀ := M.k₀
    k₁ := M.k₁
    Γ := Symbol (pool M input output)
    Λ := M.Λ
    main := M.main
    σ := M.σ
    initialState := M.initialState
    Γk₀Fin := alphabetFinite _ _
    m := fun l => encode _ (M.m l) (fun _ h => Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,h⟩)) }
  input := binary input fun b => Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩))
  output := binary output fun b => Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩))
  stackEnum := enumeration M.K
  labelEnum := enumeration M.Λ
  regEnum := enumeration M.σ
  symbolEnum := fun k => @enumeration _ (alphabetFinite _ k)
  labelEq := Classical.decEq _
  regEq := Classical.decEq _
  symbolEq := fun _ => Classical.decEq _

end

end NPOracle.TodaExistential.Timed.FiniteControl
