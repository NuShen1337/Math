import Theoretical.Source.SupportRegCSPUniform

/-! Globally fixed polynomial-time readers for the actual regularized graph.
Vertex/dart/symbol indices are the upstream canonical NumEnc indices. The
alphabet numbering, when supplied, is fixed before every input circuit. -/
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
noncomputable section
namespace NuSeal.Exploration.SupportRegCSPBridge
open Complexity

/-- Actual regular graph order, read in unary by one globally fixed algorithm. -/
def uniformOrder (x : List Bool) : Nat := 2*gEdges (uniformGapEncoding x)

theorem uniformOrder_unary : UnaryFn uniformOrder :=
  (UnaryFn.const 2).mul (UnaryFn.length (gEdgesFn_mem_FP uniformGapEncoding_mem_FP))

theorem uniformOrder_eq (x : List Bool) :
    uniformOrder x = ((uniformGapGraph x).preprocess family).graph.order := by
  rw [uniformOrder, uniformGapEncoding_eq, gEdges_encGraph,
    ConstraintGraph.order_preprocess]

theorem uniformOrder_pos (x : List Bool) : 0 < uniformOrder x := by
  rw [uniformOrder, uniformGapEncoding_eq, gEdges_encGraph, uniformGapGraph_numEdges]
  exact Nat.mul_pos (by decide) (gapNumEdges_pos (uniformPadding.positive _))

/-- Input: pair encodedCNF (pair unaryVertex unaryDart). Output: rotated pair. -/
def uniformRotation (z : List Bool) : List Bool :=
  preRotFn algF (2*Polynomial.X) family.degree
    (pair (uniformGapEncoding (pairFst z)) (pairSnd z))

theorem uniformRotation_mem_FP : uniformRotation ∈ FP := by
  have hg : (fun z : List Bool => uniformGapEncoding (pairFst z)) ∈ FP :=
    mem_FP_of_eq (mem_FP_comp Cobham.fstBlock_mem_FP uniformGapEncoding_mem_FP) (fun _ => rfl)
  have hin : (fun z : List Bool => pair
      (uniformGapEncoding (pairFst z)) (pairSnd z)) ∈ FP :=
    Cobham.pairFn_mem_FP hg Cobham.sndBlock_mem_FP
  have hout := mem_FP_comp hin (preRotFn_mem_FP algF (2*Polynomial.X) family.degree)
  apply mem_FP_of_eq hout
  intro z
  simp only [Function.comp_apply, uniformRotation]

theorem uniformRotation_num_eq (x : List Bool) (v d : Nat)
    (hv : v < 2*(uniformGapGraph x).numEdges) (hd : d < degree) :
    uniformRotation (pair x (pair (List.replicate v true) (List.replicate d true))) =
      pair (List.replicate ((uniformGapGraph x).preRotNum family v d).1 true)
        (List.replicate ((uniformGapGraph x).preRotNum family v d).2 true) := by
  have hpol (n : Nat) : algF.fitLevel algHd n ≤ (2*Polynomial.X : Polynomial Nat).eval n := by
    simpa using algF.fitLevel_le algHd n
  rw [uniformRotation, pairFst_pair, pairSnd_pair, uniformGapEncoding_eq]
  exact preRotFn_eq (uniformGapGraph x) algF (2*Polynomial.X) algHd
    v d hv hd (fun _ => hpol _) (hpol _)

theorem uniformRotation_eq (x : List Bool) (v : (uniformGapGraph x).HalfEdge)
    (d : ((uniformGapGraph x).preprocess family).graph.D) :
    uniformRotation (pair x
      (pair (List.replicate (NumEnc.enc v) true) (List.replicate (NumEnc.enc d) true))) =
      pair
        (List.replicate (NumEnc.enc (((uniformGapGraph x).preprocess family).graph.rot (v,d)).1) true)
        (List.replicate (NumEnc.enc (((uniformGapGraph x).preprocess family).graph.rot (v,d)).2) true) := by
  rw [uniformRotation, pairFst_pair, pairSnd_pair, uniformGapEncoding_eq]
  exact preprocessRotation_eq (uniformGapGraph x) v d

/-- Constraint query convention:
pair encodedCNF (pair unaryVertex (pair unaryDart (pair unarySymbolA unarySymbolB))). -/
def queryVertex (z : List Bool) : List Bool := pairFst (pairSnd z)
def queryDart (z : List Bool) : List Bool := pairFst (pairSnd (pairSnd z))
def queryA (z : List Bool) : List Bool := pairFst (pairSnd (pairSnd (pairSnd z)))
def queryB (z : List Bool) : List Bool := pairSnd (pairSnd (pairSnd (pairSnd z)))

theorem queryVertex_mem_FP : queryVertex ∈ FP :=
  mem_FP_of_eq (mem_FP_comp Cobham.sndBlock_mem_FP Cobham.fstBlock_mem_FP) (fun _ => rfl)
theorem queryDart_mem_FP : queryDart ∈ FP :=
  mem_FP_of_eq (mem_FP_comp Cobham.sndBlock_mem_FP queryVertex_mem_FP) (fun _ => rfl)
theorem queryA_mem_FP : queryA ∈ FP :=
  mem_FP_of_eq (mem_FP_comp Cobham.sndBlock_mem_FP queryDart_mem_FP) (fun _ => rfl)
theorem queryB_mem_FP : queryB ∈ FP := by
  have h := mem_FP_comp Cobham.sndBlock_mem_FP Cobham.sndBlock_mem_FP
  exact mem_FP_of_eq (mem_FP_comp h h) (fun _ => rfl)

def uniformCodeBlock (z : List Bool) : List Bool :=
  (recThd (pairSnd (uniformGapEncoding (pairFst z)))
    (divC 2 (queryVertex z)).length).take cRel

theorem uniformCodeBlock_mem_FP : uniformCodeBlock ∈ FP := by
  have hg : (fun z : List Bool => uniformGapEncoding (pairFst z)) ∈ FP :=
    mem_FP_of_eq (mem_FP_comp Cobham.fstBlock_mem_FP uniformGapEncoding_mem_FP) (fun _ => rfl)
  exact take_mem_FP (gCodeFn_mem_FP (divC_mem_FP queryVertex_mem_FP 2) hg) (UnaryFn.const cRel)

variable [NumEnc DinurAlpha]

/-- Every field that determines the local relation is bounded by a global constant. -/
def uniformConstraintKey (z : List Bool) : List Bool :=
  pair (uniformCodeBlock z)
    (pair (modC 2 (queryVertex z))
      (pair ((queryDart z).take degree)
        (pair ((queryA z).take (NumEnc.card DinurAlpha))
          ((queryB z).take (NumEnc.card DinurAlpha)))))

theorem uniformConstraintKey_mem_FP : uniformConstraintKey ∈ FP := by
  exact Cobham.pairFn_mem_FP uniformCodeBlock_mem_FP
    (Cobham.pairFn_mem_FP (modC_mem_FP queryVertex_mem_FP 2)
      (Cobham.pairFn_mem_FP (take_mem_FP queryDart_mem_FP (UnaryFn.const degree))
        (Cobham.pairFn_mem_FP
          (take_mem_FP queryA_mem_FP (UnaryFn.const (NumEnc.card DinurAlpha)))
          (take_mem_FP queryB_mem_FP (UnaryFn.const (NumEnc.card DinurAlpha))))))

theorem uniformConstraintKey_length_le (z : List Bool) :
    (uniformConstraintKey z).length ≤
      2*cRel+2*degree+3*NumEnc.card DinurAlpha+10 := by
  have hp : (queryVertex z).length % 2 < 2 := Nat.mod_lt _ (by decide)
  simp only [uniformConstraintKey, uniformCodeBlock, pair_length, List.length_take,
    modC_eq, List.length_replicate]
  omega

/-- The fixed finite relation table, after the polynomial-time reader extracts its key. -/
def constraintFromKey (z : List Bool) : Bool :=
  preRelCode DinurAlpha family.degree (pairFst z).length
    (pairFst (pairSnd z)).length
    (pairFst (pairSnd (pairSnd z))).length
    ((NumEnc.dec (pairFst (pairSnd (pairSnd (pairSnd z)))).length : Option DinurAlpha).getD default)
    ((NumEnc.dec (pairSnd (pairSnd (pairSnd (pairSnd z)))).length : Option DinurAlpha).getD default)

def uniformConstraint (z : List Bool) : List Bool :=
  [constraintFromKey (uniformConstraintKey z)]

/-- A single global one-bit FP constraint accessor. -/
theorem uniformConstraint_mem_FP : uniformConstraint ∈ FP :=
  mem_FP_of_bounded_key uniformConstraintKey_mem_FP uniformConstraintKey_length_le
    (fun z => [constraintFromKey z])

/-- Agreement on every actual numbered vertex, dart and pair of symbols. -/
theorem uniformConstraint_eq (x : List Bool) (v : (uniformGapGraph x).HalfEdge)
    (d : ((uniformGapGraph x).preprocess family).graph.D) (a b : DinurAlpha) :
    uniformConstraint (pair x (pair (List.replicate (NumEnc.enc v) true)
      (pair (List.replicate (NumEnc.enc d) true)
        (pair (List.replicate (NumEnc.enc a) true) (List.replicate (NumEnc.enc b) true))))) =
      [((uniformGapGraph x).preprocess family).rel v d a b] := by
  have hv : NumEnc.enc v / 2 = v.1.val := by
    rw [ConstraintGraph.enc_halfEdge, ConstraintGraph.halfCode]
    cases v.2 <;> simp
    omega
  have hd : NumEnc.enc d ≤ degree := by
    have h := NumEnc.enc_lt d
    rw [NumEnc.card_eq_fintype_card] at h
    change NumEnc.enc d < ((uniformGapGraph x).preprocess family).graph.deg at h
    rw [ConstraintGraph.deg_preprocess] at h
    exact le_of_lt h
  have ha := le_of_lt (NumEnc.enc_lt a)
  have hb := le_of_lt (NumEnc.enc_lt b)
  have hc : (recThd (pairSnd (uniformGapEncoding x)) (NumEnc.enc v / 2)).length =
      codeOfRel ((uniformGapGraph x).rel v.1) := by
    rw [length_recThd_sndBlock, uniformGapEncoding_eq, hv, gCode_encGraph]
  have hclt : codeOfRel ((uniformGapGraph x).rel v.1) ≤ cRel :=
    le_of_lt (codeOfRel_lt _)
  simp only [uniformConstraint, constraintFromKey, uniformConstraintKey, uniformCodeBlock,
    queryVertex, queryDart, queryA, queryB, pairFst_pair, pairSnd_pair,
    divC_eq, modC_eq, List.length_replicate, List.length_take,
    hc, Nat.min_eq_right hclt, Nat.min_eq_right hd,
    Nat.min_eq_right ha, Nat.min_eq_right hb, NumEnc.dec_enc, Option.getD_some]
  rw [preRelCode_mod]
  exact congrArg List.singleton (preRel_eq (uniformGapGraph x) family v d a b).symm

end NuSeal.Exploration.SupportRegCSPBridge
