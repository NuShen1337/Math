import Theoretical.Source.SupportRegCSPBridge

/-! Explicit numeric access to the actual regularized support gap graph.
The canonical upstream NumEnc indices replace arbitrary finite enumeration
for this access interface. Only the upstream-approved algorithm closure is used. -/
set_option maxRecDepth 8000
set_option maxHeartbeats 150000
noncomputable section
namespace NuSeal.Exploration.SupportRegCSPBridge
open Complexity
open NuSeal.Compiler NuSeal.NandArithmetic

/-- Input convention: pair key (pair unaryVertex unaryDart). -/
def sourceRotation {r k : Nat} (f : Circuit (1+r) k) (z : List Bool) : List Bool :=
  preRotFn algF (2*Polynomial.X) family.degree
    (pair (sourceGapEncoding f (pairFst z)) (pairSnd z))

theorem sourceRotation_mem_FP {r k : Nat} (f : Circuit (1+r) k) :
    sourceRotation f ∈ FP := by
  have hg : (fun z : List Bool => sourceGapEncoding f (pairFst z)) ∈ FP :=
    mem_FP_of_eq (mem_FP_comp Cobham.fstBlock_mem_FP (sourceGapEncoding_mem_FP f))
      (fun _ => rfl)
  have hin : (fun z : List Bool => pair
      (sourceGapEncoding f (pairFst z)) (pairSnd z)) ∈ FP :=
    Cobham.pairFn_mem_FP hg Cobham.sndBlock_mem_FP
  have hout := mem_FP_comp hin (preRotFn_mem_FP algF (2*Polynomial.X) family.degree)
  apply mem_FP_of_eq hout
  intro z
  simp only [Function.comp_apply, sourceRotation]

/-- The upstream preprocessing algorithm computes the canonical rotation. -/
theorem preprocessRotation_eq (G : ConstraintGraph DinurAlpha)
    (v : G.HalfEdge) (d : (G.preprocess family).graph.D) :
    preRotFn algF (2*Polynomial.X) family.degree
      (pair (encGraph G)
        (pair (List.replicate (NumEnc.enc v) true) (List.replicate (NumEnc.enc d) true))) =
      pair (List.replicate (NumEnc.enc ((G.preprocess family).graph.rot (v,d)).1) true)
        (List.replicate (NumEnc.enc ((G.preprocess family).graph.rot (v,d)).2) true) := by
  have hpol (n : Nat) : algF.fitLevel algHd n ≤ (2*Polynomial.X : Polynomial Nat).eval n := by
    simpa using algF.fitLevel_le algHd n
  have hv : NumEnc.enc v < 2*G.numEdges := by
    have h := NumEnc.enc_lt v
    simpa only [NumEnc.card_eq_fintype_card, ConstraintGraph.HalfEdge,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm] using h
  have hd : NumEnc.enc d < 2+2*family.degree := by
    have h := NumEnc.enc_lt d
    rw [NumEnc.card_eq_fintype_card] at h
    change NumEnc.enc d < (G.preprocess family).graph.deg at h
    simpa only [ConstraintGraph.deg_preprocess] using h
  have h := preRotFn_eq G algF (2*Polynomial.X) algHd
    (NumEnc.enc v) (NumEnc.enc d) hv hd (fun _ => hpol _) (hpol _)
  change _ = pair (List.replicate (G.preRotNum family (NumEnc.enc v) (NumEnc.enc d)).1 true)
    (List.replicate (G.preRotNum family (NumEnc.enc v) (NumEnc.enc d)).2 true) at h
  rw [G.preRotNum_eq family v d] at h
  exact h

/-- Raw-number interface, with range checks matching the actual graph and fixed degree. -/
theorem sourceRotation_num_eq {r k : Nat} (f : Circuit (1+r) k) (x : List Bool)
    (v d : Nat) (hv : v < 2*(sourceGapGraph f x).numEdges) (hd : d < degree) :
    sourceRotation f (pair x (pair (List.replicate v true) (List.replicate d true))) =
      pair (List.replicate ((sourceGapGraph f x).preRotNum family v d).1 true)
        (List.replicate ((sourceGapGraph f x).preRotNum family v d).2 true) := by
  have hpol (n : Nat) : algF.fitLevel algHd n ≤ (2*Polynomial.X : Polynomial Nat).eval n := by
    simpa using algF.fitLevel_le algHd n
  rw [sourceRotation, pairFst_pair, pairSnd_pair, sourceGapEncoding_eq]
  exact preRotFn_eq (sourceGapGraph f x) algF (2*Polynomial.X) algHd
    v d hv hd (fun _ => hpol _) (hpol _)

/-- The canonical numbers compute the genuine rotation, not an assumed table. -/
theorem sourceRotation_eq {r k : Nat} (f : Circuit (1+r) k) (x : List Bool)
    (v : (sourceGapGraph f x).HalfEdge)
    (d : ((sourceGapGraph f x).preprocess family).graph.D) :
    sourceRotation f (pair x
      (pair (List.replicate (NumEnc.enc v) true) (List.replicate (NumEnc.enc d) true))) =
      pair
        (List.replicate (NumEnc.enc
          (((sourceGapGraph f x).preprocess family).graph.rot (v,d)).1) true)
        (List.replicate (NumEnc.enc
          (((sourceGapGraph f x).preprocess family).graph.rot (v,d)).2) true) := by
  rw [sourceRotation, pairFst_pair, pairSnd_pair, sourceGapEncoding_eq]
  exact preprocessRotation_eq (sourceGapGraph f x) v d

/-- Numeric constraint access uses the original amplified edge's encoded relation. -/
def sourceConstraint {r k : Nat} (f : Circuit (1+r) k) (x : List Bool)
    (v d : Nat) (a b : DinurAlpha) : Bool :=
  preRelCode DinurAlpha family.degree
    (gCode (sourceGapEncoding f x) (v/2)) v d a b

/-- Exact agreement of every canonical regularized constraint with its encoded reader. -/
theorem sourceConstraint_eq {r k : Nat} (f : Circuit (1+r) k) (x : List Bool)
    (v : (sourceGapGraph f x).HalfEdge)
    (d : ((sourceGapGraph f x).preprocess family).graph.D) (a b : DinurAlpha) :
    sourceConstraint f x (NumEnc.enc v) (NumEnc.enc d) a b =
      ((sourceGapGraph f x).preprocess family).rel v d a b := by
  have hv : NumEnc.enc v / 2 = v.1.val := by
    rw [ConstraintGraph.enc_halfEdge, ConstraintGraph.halfCode]
    cases v.2 <;> simp
    omega
  rw [sourceConstraint, sourceGapEncoding_eq, hv, gCode_encGraph]
  exact (preRel_eq (sourceGapGraph f x) family v d a b).symm

end NuSeal.Exploration.SupportRegCSPBridge
