import Theoretical.Source.EncodedCoverAccess
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
noncomputable section
namespace NuSeal.Exploration.EncodedCover
open Complexity SupportRegCSPBridge
variable [NumEnc DinurAlpha]

abbrev sourceReg (x : List Bool) := (uniformGapGraph x).preprocess family

def numberedData (x : List Bool) :=
  RegularEndpointGame.diagonalized (RegCSPNumberedAdapter.data ((uniformGapGraph x).preprocess family))

@[simp] theorem diagonalBit_eq (x : List Bool) (v : ((uniformGapGraph x).preprocess family).graph.V)
    (d : ((uniformGapGraph x).preprocess family).graph.D) (a b : Fin alphabet) :
    diagonalBit x (NumEnc.enc v) (NumEnc.enc d) a b =
      (numberedData x).constraint (RegCSPNumberedAdapter.dartEquiv ((uniformGapGraph x).preprocess family) (v,d)) a b := by
  have ha : RegCSPNumberedAdapter.alphabetEquiv ((uniformGapGraph x).preprocess family) (symbol a) = a :=
    (NumEnc.equivFinCard DinurAlpha).apply_symm_apply a
  have hb : RegCSPNumberedAdapter.alphabetEquiv ((uniformGapGraph x).preprocess family) (symbol b) = b :=
    (NumEnc.equivFinCard DinurAlpha).apply_symm_apply b
  have hr := RegCSPNumberedAdapter.constraint_encode ((uniformGapGraph x).preprocess family) (v,d) (symbol a) (symbol b)
  rw [ha,hb] at hr
  simp only [numberedData, RegularEndpointGame.diagonalized,
    RegCSPNumberedAdapter.vertex_encode, RegCSPNumberedAdapter.neighbor_encode]
  rw [hr]
  unfold diagonalBit
  have hn : neighborNum x (NumEnc.enc v) (NumEnc.enc d) =
      NumEnc.enc (((uniformGapGraph x).preprocess family).graph.nbr v d) :=
    neighborNum_eq x v d
  have hrel : relationBit x (NumEnc.enc v) (NumEnc.enc d) a b =
      ((uniformGapGraph x).preprocess family).rel v d (symbol a) (symbol b) :=
    relationBit_eq x v d a b
  rw [hn, hrel]
  have he : (NumEnc.enc v = NumEnc.enc (((uniformGapGraph x).preprocess family).graph.nbr v d)) ↔
      RegCSPNumberedAdapter.vertexEquiv ((uniformGapGraph x).preprocess family) v =
        RegCSPNumberedAdapter.vertexEquiv ((uniformGapGraph x).preprocess family) (((uniformGapGraph x).preprocess family).graph.nbr v d) :=
    by
      constructor
      · intro h
        apply Fin.ext
        simpa only [RegCSPNumberedAdapter.vertexEquiv_val] using h
      · intro h
        have hh := congrArg Fin.val h
        simpa only [RegCSPNumberedAdapter.vertexEquiv_val] using hh
  simp only [he]

/-- The constant finite table operation, independently of its runtime readers. -/
def localTruth (t : Fin alphabet × Fin alphabet → Bool) : Bool :=
  @decide (∃ a b : Fin alphabet, t (a,b)=true) (Classical.propDecidable _)

def localSat (x : List Bool) (v d : Nat) : Bool :=
  localTruth (fun p => diagonalBit x v d p.1 p.2)

theorem localSat_true_iff (x : List Bool) (v d : Nat) :
    localSat x v d = true ↔ ∃ a b : Fin alphabet, diagonalBit x v d a b = true := by
  exact @decide_eq_true_iff (∃ a b : Fin alphabet, diagonalBit x v d a b = true)
    (Classical.propDecidable _)

theorem localSat_mem_FP {X : List Bool → List Bool} {v d : List Bool → Nat}
    (hX : X ∈ FP) (hv : UnaryFn v) (hd : UnaryFn d) :
    (fun z => [localSat (X z) (v z) (d z)]) ∈ FP := by
  exact fintype_bool_map_mem_FP
    (fun (p : Fin alphabet × Fin alphabet) z => diagonalBit (X z) (v z) (d z) p.1 p.2)
    (fun p => diagonalBit_mem_FP hX hv hd p.1 p.2)
    (fun t => [localTruth t])


open Classical in
/-- A polynomially bounded check of all local constraints; no SAT oracle occurs. -/
def globallyLocal (x : List Bool) : Bool :=
  decide (∀ v < uniformOrder x, ∀ d < degree, localSat x v d=true)

theorem globallyLocal_mem_FP : (fun x => [globallyLocal x]) ∈ FP := by
  classical
  have hX : (fun z : List Bool => pairFst (pairFst z)) ∈ FP :=
    mem_FP_of_eq (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP)
      (fun z => by simp only [Function.comp_apply])
  have hv : UnaryFn (fun z : List Bool => (pairSnd (pairFst z)).length) :=
    UnaryFn.index.lift
  have ht := FPPred.of_flag (localSat_mem_FP hX hv UnaryFn.index)
  have hd := FPPred.forall_lt (UnaryFn.const degree) ht
  have hvv := FPPred.forall_lt uniformOrder_unary hd
  apply mem_FP_of_eq hvv.flag_mem_FP
  intro x
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate,globallyLocal]

@[simp] theorem globallyLocal_eq (x : List Bool) :
    globallyLocal x=true ↔ RegularConstraintGame.LocallySatisfiable (numberedData x) := by
  classical
  simp only [globallyLocal,decide_eq_true_eq]
  constructor
  · intro h p
    obtain ⟨⟨v,d⟩,rfl⟩ := (RegCSPNumberedAdapter.dartEquiv ((uniformGapGraph x).preprocess family)).surjective p
    have hv : NumEnc.enc v < uniformOrder x := by
      rw [uniformOrder_eq]
      have hh := NumEnc.enc_lt v
      rw [NumEnc.card_eq_fintype_card] at hh
      exact hh
    have hd : NumEnc.enc d < degree := by
      have hd := NumEnc.enc_lt d
      rw [NumEnc.card_eq_fintype_card] at hd
      change NumEnc.enc d < ((uniformGapGraph x).preprocess family).graph.deg at hd
      simpa only [ConstraintGraph.deg_preprocess,degree] using hd
    have hh := h (NumEnc.enc v) hv (NumEnc.enc d) hd
    obtain ⟨a,b,hab⟩ := (localSat_true_iff _ _ _).mp hh
    exact ⟨a,b,(diagonalBit_eq x v d a b) ▸ hab⟩
  · intro h v hv d hd
    have hv' : v < ((uniformGapGraph x).preprocess family).graph.order := by simpa only [uniformOrder_eq] using hv
    have hd' : d < ((uniformGapGraph x).preprocess family).graph.deg := by
      simpa only [ConstraintGraph.deg_preprocess,degree] using hd
    let vv := (RegCSPNumberedAdapter.vertexEquiv ((uniformGapGraph x).preprocess family)).symm ⟨v,hv'⟩
    let dd := (RegCSPNumberedAdapter.degreeEquiv ((uniformGapGraph x).preprocess family)).symm ⟨d,hd'⟩
    have ev : NumEnc.enc vv=v := congrArg Fin.val
      ((RegCSPNumberedAdapter.vertexEquiv ((uniformGapGraph x).preprocess family)).apply_symm_apply ⟨v,hv'⟩)
    have ed : NumEnc.enc dd=d := congrArg Fin.val
      ((RegCSPNumberedAdapter.degreeEquiv ((uniformGapGraph x).preprocess family)).apply_symm_apply ⟨d,hd'⟩)
    have hh := h (RegCSPNumberedAdapter.dartEquiv ((uniformGapGraph x).preprocess family) (vv,dd))
    rw [←ev,←ed]
    apply (localSat_true_iff _ _ _).mpr
    obtain ⟨a,b,hab⟩ := hh
    exact ⟨a,b,(diagonalBit_eq x vv dd a b).symm ▸ hab⟩

end NuSeal.Exploration.EncodedCover
#print axioms NuSeal.Exploration.EncodedCover.globallyLocal_mem_FP
#print axioms NuSeal.Exploration.EncodedCover.globallyLocal_eq
