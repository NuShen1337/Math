import Theoretical.Source.EncodedCoverFinite
import Theoretical.Source.SupportRegCSPUniformAccessors

set_option maxRecDepth 8000
set_option maxHeartbeats 400000
noncomputable section
namespace NuSeal.Exploration.EncodedCover
open Complexity SupportRegCSPBridge
local instance dinurDecEq : DecidableEq DinurAlpha := inferInstance
variable [NumEnc DinurAlpha]

noncomputable def alphabet : Nat := Fintype.card DinurAlpha
attribute [reducible] alphabet

def symbol (a : Fin alphabet) : DinurAlpha := (NumEnc.equivFinCard DinurAlpha).symm a

@[simp] theorem enc_symbol (a : Fin alphabet) : NumEnc.enc (symbol a) = a.val := by
  have h := congrArg Fin.val ((NumEnc.equivFinCard DinurAlpha).apply_symm_apply a)
  exact h

/-- Total numerical neighbor reader. Its correctness is used only on valid darts. -/
def neighborNum (x : List Bool) (v d : Nat) : Nat :=
  (pairFst (uniformRotation (pair x
    (pair (List.replicate v true) (List.replicate d true))))).length

omit [NumEnc DinurAlpha] in
theorem neighborNum_unary {X : List Bool → List Bool} {v d : List Bool → Nat}
    (hX : X ∈ FP) (hv : UnaryFn v) (hd : UnaryFn d) :
    UnaryFn (fun z => neighborNum (X z) (v z) (d z)) := by
  have hin : (fun z : List Bool => pair (X z)
      (pair (List.replicate (v z) true) (List.replicate (d z) true))) ∈ FP :=
    Cobham.pairFn_mem_FP hX (Cobham.pairFn_mem_FP hv.mem_FP hd.mem_FP)
  have hr : (fun z : List Bool => uniformRotation (pair (X z)
      (pair (List.replicate (v z) true) (List.replicate (d z) true)))) ∈ FP :=
    mem_FP_of_eq (mem_FP_comp hin uniformRotation_mem_FP) (fun z => by simp only [Function.comp_apply])
  have hp : (fun z : List Bool => pairFst (uniformRotation (pair (X z)
      (pair (List.replicate (v z) true) (List.replicate (d z) true))))) ∈ FP :=
    mem_FP_of_eq (mem_FP_comp hr Cobham.fstBlock_mem_FP) (fun z => by simp only [Function.comp_apply])
  simpa only [neighborNum] using (UnaryFn.length hp)

omit [NumEnc DinurAlpha] in

@[simp] theorem neighborNum_eq (x : List Bool) (v : (uniformGapGraph x).HalfEdge)
    (d : ((uniformGapGraph x).preprocess family).graph.D) :
    neighborNum x (NumEnc.enc v) (NumEnc.enc d) =
      NumEnc.enc (((uniformGapGraph x).preprocess family).graph.nbr v d) := by
  simp only [neighborNum,uniformRotation_eq,pairFst_pair,List.length_replicate]
  rfl

/-- The fixed alphabet's exact one-bit regularized relation reader. -/
def relationBit (x : List Bool) (v d : Nat) (a b : Fin alphabet) : Bool :=
  constraintFromKey (uniformConstraintKey (pair x (pair (List.replicate v true)
    (pair (List.replicate d true) (pair (List.replicate a.val true)
      (List.replicate b.val true))))))

theorem relationBit_mem_FP {X : List Bool → List Bool} {v d : List Bool → Nat}
    (hX : X ∈ FP) (hv : UnaryFn v) (hd : UnaryFn d) (a b : Fin alphabet) :
    (fun z => [relationBit (X z) (v z) (d z) a b]) ∈ FP := by
  exact mem_FP_comp (Cobham.pairFn_mem_FP hX (Cobham.pairFn_mem_FP hv
    (Cobham.pairFn_mem_FP hd (Cobham.pairFn_mem_FP
      (constFn_mem_FP _) (constFn_mem_FP _))))) uniformConstraint_mem_FP

@[simp] theorem relationBit_eq (x : List Bool) (v : (uniformGapGraph x).HalfEdge)
    (d : ((uniformGapGraph x).preprocess family).graph.D) (a b : Fin alphabet) :
    relationBit x (NumEnc.enc v) (NumEnc.enc d) a b =
      ((uniformGapGraph x).preprocess family).rel v d (symbol a) (symbol b) := by
  have h := uniformConstraint_eq x v d (symbol a) (symbol b)
  simp only [enc_symbol,uniformConstraint] at h
  exact List.singleton_injective h

/-- Explicit self-loop diagonal repair, before default-pair search. -/
def diagonalBit (x : List Bool) (v d : Nat) (a b : Fin alphabet) : Bool :=
  if v = neighborNum x v d then decide (a=b) && relationBit x v d a b
  else relationBit x v d a b

theorem diagonalBit_mem_FP {X : List Bool → List Bool} {v d : List Bool → Nat}
    (hX : X ∈ FP) (hv : UnaryFn v) (hd : UnaryFn d) (a b : Fin alphabet) :
    (fun z => [diagonalBit (X z) (v z) (d z) a b]) ∈ FP := by
  have he := (FPPred.eq hv (neighborNum_unary hX hv hd)).flag_mem_FP
  have hr := relationBit_mem_FP hX hv hd a b
  have h := finite_bool_map_mem_FP (n := 2)
    (fun i z => if i=0 then decide (v z=neighborNum (X z) (v z) (d z))
      else relationBit (X z) (v z) (d z) a b)
    (fun i => by fin_cases i <;> simp only [↓reduceIte, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, one_ne_zero]; exact he; exact hr)
    (fun f => [if f 0 then decide (a=b) && f 1 else f 1])
  apply mem_FP_of_eq h
  intro z
  simp only [Fin.isValue,ite_true,one_ne_zero,ite_false]
  simp [diagonalBit]


end NuSeal.Exploration.EncodedCover
#print axioms NuSeal.Exploration.EncodedCover.diagonalBit_mem_FP
