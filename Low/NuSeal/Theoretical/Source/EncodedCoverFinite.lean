import Theoretical.Transfer.NumberedFixedCover
import Theoretical.Source.SupportRegCSPAccessors

/-! Fixed finite observations of polynomial-time bit queries. All tables here
have sizes fixed before the source input; no complete runtime source table is
hardwired. -/
set_option maxRecDepth 8000
noncomputable section
namespace NuSeal.Exploration.EncodedCover
open Complexity

/-- A fixed finite bundle of checked one-bit queries is a checked FP output. -/
theorem finite_bits_mem_FP {n : Nat} (b : Fin n → List Bool → Bool)
    (hb : ∀ i, (fun z => [b i z]) ∈ FP) :
    (fun z => List.ofFn (fun i => b i z)) ∈ FP := by
  induction n with
  | zero => simpa using constFn_mem_FP ([] : List Bool)
  | succ n ih =>
    have ht := ih (fun i => b i.succ) (fun i => hb i.succ)
    apply mem_FP_of_eq (Cobham.appendFn_mem_FP (hb 0) ht)
    intro z
    simp [List.ofFn_succ]

/-- An arbitrary fixed finite truth-table operation on checked bits is FP. -/
theorem finite_bool_map_mem_FP {n : Nat} (b : Fin n → List Bool → Bool)
    (hb : ∀ i, (fun z => [b i z]) ∈ FP) (f : (Fin n → Bool) → List Bool) :
    (fun z => f (fun i => b i z)) ∈ FP := by
  have h := mem_FP_of_bounded_key (finite_bits_mem_FP b hb)
    (L := n) (fun z => by simp) (fun s => f (fun i => s[i.val]?.getD false))
  apply mem_FP_of_eq h
  intro z
  simp

/-- Finite types may index constant truth tables, independently of the source. -/
theorem fintype_bool_map_mem_FP {ι : Type} [Fintype ι]
    (b : ι → List Bool → Bool) (hb : ∀ i, (fun z => [b i z]) ∈ FP)
    (f : (ι → Bool) → List Bool) : (fun z => f (fun i => b i z)) ∈ FP := by
  classical
  let e := Fintype.equivFin ι
  have h := finite_bool_map_mem_FP (fun j => b (e.symm j))
    (fun j => hb (e.symm j)) (fun s => f (fun i => s (e i)))
  apply mem_FP_of_eq h
  intro z
  simp

open Classical in
/-- Arbitrary finite combination of polynomial-time predicates. -/
theorem fintype_pred_map {ι : Type} [Fintype ι]
    (p : ι → List Bool → Prop) (hp : ∀ i, FPPred (p i))
    (f : (ι → Bool) → Prop) :
    FPPred (fun z => f (fun i => decide (p i z))) := by
  classical
  exact FPPred.of_flag (fintype_bool_map_mem_FP
    (fun i z => decide (p i z)) (fun i => (hp i).flag_mem_FP)
    (fun s => [decide (f s)])) |>.of_iff (fun z => by simp)

/-- Selecting among a fixed finite family preserves polynomial time. -/
theorem select_finite_bool_mem_FP {ι : Type} [Fintype ι]
    (choose : List Bool → ι) (hc : ∀ i, FPPred (fun z => choose z=i))
    (b : ι → List Bool → Bool) (hb : ∀ i, (fun z => [b i z]) ∈ FP) :
    (fun z => [b (choose z) z]) ∈ FP := by
  classical
  let f : ι × Bool → List Bool → Bool := fun p z =>
    if p.2 then decide (choose z=p.1) else b p.1 z
  have hf (p : ι × Bool) : (fun z => [f p z]) ∈ FP := by
    rcases p with ⟨i,c⟩
    cases c
    · exact hb i
    · exact (hc i).flag_mem_FP
  have ht := fintype_bool_map_mem_FP f hf
    (fun v => [decide (∃ i, v (i,true)=true ∧ v (i,false)=true)])
  apply mem_FP_of_eq ht
  intro z
  simp [f]

/-- Total finite mode reader from a unary header, with fixed modulus. -/
def finiteMode {ι : Type} [Fintype ι] [Nonempty ι] (z : List Bool) : ι :=
  (Fintype.equivFin ι).symm ⟨(pairFst z).length % Fintype.card ι,
    Nat.mod_lt _ Fintype.card_pos⟩

theorem finiteMode_pred {ι : Type} [Fintype ι] [Nonempty ι] (i : ι) :
    FPPred (fun z => finiteMode z=i) := by
  have h := FPPred.eq ((UnaryFn.length Cobham.fstBlock_mem_FP).mod
    (UnaryFn.const (Fintype.card ι))) (UnaryFn.const ((Fintype.equivFin ι) i).val)
  apply h.of_iff
  intro z
  simp only [finiteMode, Equiv.symm_apply_eq,Fin.ext_iff]

@[simp] theorem finiteMode_encode {ι : Type} [Fintype ι] [Nonempty ι]
    (i : ι) (data : List Bool) :
    finiteMode (pair (List.replicate ((Fintype.equivFin ι) i).val true) data)=i := by
  apply (Fintype.equivFin ι).injective
  simp only [finiteMode, Equiv.apply_symm_apply,pairFst_pair,List.length_replicate]
  apply Fin.ext
  exact Nat.mod_eq_of_lt ((Fintype.equivFin ι) i).isLt

/-- Fixed-width public descriptor lists use nested unary pairs. -/
def encodeNumbers : List Nat → List Bool
  | [] => []
  | n::ns => pair (List.replicate n true) (encodeNumbers ns)

def numberAt : Nat → List Bool → Nat
  | 0,z => (pairFst z).length
  | i+1,z => numberAt i (pairSnd z)

theorem numberAt_unary (i : Nat) : UnaryFn (numberAt i) := by
  induction i with
  | zero => exact UnaryFn.length Cobham.fstBlock_mem_FP
  | succ i ih => exact ih.comp Cobham.sndBlock_mem_FP

@[simp] theorem numberAt_encodeNumbers {n : Nat} (v : Fin n → Nat) (i : Fin n) :
    numberAt i.val (encodeNumbers (List.ofFn v)) = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ]
    cases i using Fin.cases with
    | zero => simp [encodeNumbers,numberAt,pairFst_pair]
    | succ i =>
      simp only [Fin.val_succ,encodeNumbers,numberAt,pairSnd_pair]
      exact ih (fun j => v j.succ) i

end NuSeal.Exploration.EncodedCover
#print axioms NuSeal.Exploration.EncodedCover.fintype_bool_map_mem_FP
