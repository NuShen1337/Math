import Theoretical.Transfer.NativeComplexity

/-! The padding exponent of the actual uniform support map. The powers are
computed from the serialized CNF, the upstream global padding polynomial,
the fixed PCP round factor and the repetitions used for the gap-32 cover. -/
noncomputable section
namespace NuSeal.NativePaddingDegree
open Complexity Exploration Exploration.SupportRegCSPBridge Exploration.SupportCNFBridge NandArithmetic
local instance : NumEnc DinurAlpha := NumEnc.ofFintype DinurAlpha
set_option maxRecDepth 8000
set_option maxHeartbeats 350000
attribute [local irreducible] uniformPadding growthExp algF gapNumEdges

def graphPower (p g : ℕ) := p * (g+1)
def coverPower (v t : ℕ) := 2 * ((2*v)*t)
def edgeDegree := graphPower uniformPadding.poly.natDegree (growthExp algF algHd)
def sourceDegree (t : ℕ) := coverPower edgeDegree t

private theorem polynomial_edge_bound (q : Polynomial ℕ) (g : ℕ) (edges : ℕ → ℕ)
    (edgeEstimate : ∀ n, edges n ≤ (2*q.eval n+1)^g*q.eval n) :
    ∃ A : ℕ, ∀ n, edges n ≤ A*(n+1)^graphPower q.natDegree g := by
  let S := ∑ i ∈ Finset.range (q.natDegree+1), q.coeff i
  refine ⟨(2*S+1)^g*S, fun n => ?_⟩
  let z := (n+1)^q.natDegree
  have hz : 1 ≤ z := Nat.one_le_pow _ _ (by omega)
  have hv : q.eval n ≤ S*z := by
    dsimp only [S,z]
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
    have hi' : i ≤ q.natDegree := by simpa [Nat.lt_succ_iff] using hi
    exact (Nat.pow_le_pow_left (by omega : n ≤ n+1) i).trans
      (Nat.pow_le_pow_right (by omega) hi')
  have hw : 2*q.eval n+1 ≤ (2*S+1)*z := by nlinarith
  calc
    edges n ≤ (2*q.eval n+1)^g*q.eval n := edgeEstimate n
    _ ≤ ((2*S+1)*z)^g*(S*z) := Nat.mul_le_mul (Nat.pow_le_pow_left hw g) hv
    _ = (2*S+1)^g*S*(n+1)^graphPower q.natDegree g := by
      change _ = (2*S+1)^g*S*(n+1)^(q.natDegree*(g+1))
      rw [pow_mul, pow_succ, mul_pow]
      dsimp only [z]
      ring

private theorem edge_bound : ∃ A : ℕ, ∀ n,
    gapNumEdges uniformPadding.poly n ≤ A*(n+1)^edgeDegree := by
  apply polynomial_edge_bound uniformPadding.poly (growthExp algF algHd)
  intro n
  rw [gapNumEdges]
  exact Nat.mul_le_mul_right _ (pow_edgeFactor_le algF algHd _)

attribute [local irreducible] edgeDegree
private theorem graph_order_bound (A B : ℕ)
    (hAB : ∀ n, gapNumEdges uniformPadding.poly n ≤ A*(n+1)^B) :
    ∃ C : ℕ, ∀ (r k : ℕ) (f : Circuit (1+r) k) (key : Fin k → Bool),
      (uniformSourceRegCSP f key).graph.order ≤ C*(f.gates+f.wires+k+2)^(2*B) := by
  refine ⟨2*A*61^B,?_⟩
  intro r k f key
  let n := f.gates+f.wires+k+2
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hcl : 3*f.gates+1+k ≤ 3*n := by dsimp [n]; omega
  have hwi : 6*f.wires+14 ≤ 20*n := by dsimp [n]; omega
  have henc := supportCNF_encode_length_bound f key
  have hprod := Nat.mul_le_mul hcl hwi
  have hlen : (SAT.CNF.encode (supportCNF f key)).length + 1 ≤ 61*n^2 := by
    have hs : 1 ≤ n^2 := Nat.one_le_pow _ _ hn
    nlinarith
  rw [uniformSourceRegCSP_order]
  calc
    2*gapNumEdges uniformPadding.poly (SAT.CNF.encode (supportCNF f key)).length
        ≤ 2*(A*((SAT.CNF.encode (supportCNF f key)).length+1)^B) :=
      Nat.mul_le_mul_left 2 (hAB _)
    _ ≤ 2*(A*(61*n^2)^B) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hlen B))
    _ = (2*A*61^B)*n^(2*B) := by rw [mul_pow, ← pow_mul]; ring

private theorem graph_bound : ∃ A : ℕ, ∀ (r k : ℕ) (f : Circuit (1+r) k) (key : Fin k → Bool),
    (uniformSourceRegCSP f key).graph.order ≤ A*(f.gates+f.wires+k+2)^(2*edgeDegree) := by
  obtain ⟨A, hA⟩ := edge_bound
  exact graph_order_bound A edgeDegree hA

private theorem cover_bound (t A B : ℕ)
    (hAB : ∀ (r k : ℕ) (f : Circuit (1+r) k) (key : Fin k → Bool),
      (uniformSourceRegCSP f key).graph.order ≤ A*(f.gates+f.wires+k+2)^B) :
    ∃ C : ℕ, ∀ (r k : ℕ) (f : Circuit (1+r) k) (key : Fin k → Bool),
    let c := SupportFixedCover.cover f key t
    c.rows+c.columns+c.threshold+1 ≤ C*(f.gates+f.wires+k+2)^(B*t) := by
  let P := (SmallPartitionSystem.points ((Fintype.card DinurAlpha)^t) 128).card
  let L := (Fintype.card DinurAlpha)^t
  let R := (Fintype.card DinurAlpha*Fintype.card DinurAlpha)^t
  let E := 2*A*degree^2
  let Q := A*degree
  refine ⟨E^t*P+Q^t*(L+R+2)+1,?_⟩
  intro r k f key
  let n := f.gates+f.wires+k+2
  have hn : 1≤n := by dsimp [n]; omega
  have hnp : 1≤n^(B*t) := Nat.one_le_pow _ _ hn
  have hq : (uniformSourceRegCSP f key).graph.order*degree ≤ Q*n^B := by
    have h := Nat.mul_le_mul_right degree (hAB r k f key)
    change (uniformSourceRegCSP f key).graph.order*degree ≤ (A*n^B)*degree at h
    simpa only [Q,n,mul_assoc,mul_left_comm,mul_comm] using h
  have he : RegularConstraintGame.edgeCount (uniformSourceRegCSP f key).graph.order degree ≤
      E*n^B := by
    have h := Nat.mul_le_mul_right (2*degree) hq
    simpa only [RegularConstraintGame.edgeCount,E,Q,pow_two,mul_assoc,mul_left_comm,mul_comm] using h
  have hqp : ((uniformSourceRegCSP f key).graph.order*degree)^t ≤ Q^t*n^(B*t) := by
    simpa only [mul_pow,←pow_mul] using Nat.pow_le_pow_left hq t
  have hep : (RegularConstraintGame.edgeCount (uniformSourceRegCSP f key).graph.order degree)^t ≤
      E^t*n^(B*t) := by
    simpa only [mul_pow,←pow_mul] using Nat.pow_le_pow_left he t
  have hd := NumberedFixedCover.dimensions (uniformSourceRegCSP f key)
    (uniformSourceRegCSP_order_pos f key) t
  change (NumberedFixedCover.cover (uniformSourceRegCSP f key) _ t).rows +
    (NumberedFixedCover.cover (uniformSourceRegCSP f key) _ t).columns +
    (NumberedFixedCover.cover (uniformSourceRegCSP f key) _ t).threshold+1 ≤ _
  rw [hd.1,hd.2.1,hd.2.2,uniformSourceRegCSP_degree]
  have hp := Nat.mul_le_mul_right P hep
  have hl := Nat.mul_le_mul_right L hqp
  have hr := Nat.mul_le_mul_right R hqp
  have hk := Nat.mul_le_mul_left 2 hqp
  change _ ≤ (E^t*P+Q^t*(L+R+2)+1)*n^(B*t)
  dsimp only [P,L,R] at hp hl hr ⊢
  nlinarith

private theorem normalized_bound (t A j : ℕ)
    (hA : ∀ (r k : ℕ) (f : Circuit (1+r) k) (key : Fin k → Bool),
      let c := SupportFixedCover.cover f key t
      c.rows+c.columns+c.threshold+1 ≤ A*(f.gates+f.wires+k+2)^j) :
    ∃ C : ℕ, ∀ (r k : ℕ) (f : Circuit (1+r) k),
    SupportPublicSource.index f t ≤ C*(f.gates+f.wires+k+2)^(2*j) := by
  refine ⟨32*A^2, fun r k f => ?_⟩
  let key : Fin k → Bool := fun _ => false
  let c := SupportFixedCover.cover f key t
  let n := f.gates+f.wires+k+2
  have hs : c.rows+c.columns+c.threshold+1 ≤ A*n^j := hA r k f key
  have hi := (FixedNormalizationSource.source_index_bound c (SupportFixedSource.rows_pos f key t)).le
  rw [← SupportPublicSource.source_index f key t,SupportPublicSource.source_eq]
  calc
    (SupportFixedSource.source f key t).index ≤ 32*(c.rows+c.columns+1)*c.columns := hi
    _ ≤ 32*(A*n^j)*(A*n^j) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ = (32*A^2)*n^(2*j) := by rw [Nat.mul_comm 2 j, pow_mul]; ring

theorem index_bound (t : ℕ) : ∃ C : ℕ, ∀ (r k : ℕ) (f : Circuit (1+r) k),
    SupportPublicSource.index f t ≤ C*(f.gates+f.wires+k+2)^sourceDegree t := by
  obtain ⟨A,hA⟩ := graph_bound
  obtain ⟨C,hC⟩ := cover_bound t A (2*edgeDegree) hA
  exact normalized_bound t C _ hC

/-- One fixed repetition count supplies both the explicit index exponent and
the YES and NO semantics of the circuit actually used in the support tester. -/
theorem constructed_base :
    ∃ t c a j : ℕ, 0 < t ∧ ∀ (r k : ℕ) (f : Circuit (1+r) k),
      let N := SupportPublicSource.index f t
      ∃ red : Circuit (k+1) (N^2*N^2), SourcePromise.LegalIndex N ∧
        N ≤ c*(f.gates+f.wires+k+2)^sourceDegree t ∧ red.gates ≤ a*(f.gates+f.wires+k+2)^j ∧
        (∀ key seed, InSupport f key →
          SourcePromise.Yes N (SupportConstructedMap.evaluatedMatrix k N red (Fin.lastCases seed key))) ∧
        (∀ key seed, ¬ InSupport f key →
          SourcePromise.No N (SupportConstructedMap.evaluatedMatrix k N red (Fin.lastCases seed key))) := by
  obtain ⟨t,ht,hgap⟩ := SupportFixedCover.fixed_support_gap32
  obtain ⟨c,hc⟩ := index_bound t
  obtain ⟨a,j,hcircuits⟩ := SupportConstructedMap.exists_normalized_circuits t
  refine ⟨t,c,a,j,ht,fun r k f => ?_⟩
  obtain ⟨red,heval,hgates⟩ := hcircuits r k f
  refine ⟨red,SupportPublicSource.index_legal f t,hc r k f,hgates,?_,?_⟩
  all_goals
    intro key seed hkey
    have he : SupportConstructedMap.evaluatedMatrix k (SupportPublicSource.index f t) red
      (Fin.lastCases seed key) = SupportPublicSource.matrix f key t := by
      funext row col
      simpa only [SupportConstructedMap.evaluatedMatrix, Fin.lastCases_castSucc] using
        heval (Fin.lastCases seed key) row col
    rw [he]
    first
    | change SourcePromise.Yes (SupportPublicSource.source f key t).index (SupportPublicSource.source f key t).matrix
    | change SourcePromise.No (SupportPublicSource.source f key t).index (SupportPublicSource.source f key t).matrix
    rw [SupportPublicSource.source_eq]
    first
    | exact FixedNormalizationSource.source_yes _ _ ((hgap r k f key).1 hkey)
    | exact FixedNormalizationSource.source_no _ _ ((hgap r k f key).2 hkey)

open EncodedOTSupportMenu SourceMapResources NativeComplexity in
theorem constructed_band :
    ∃ t : ℕ, 0 < t ∧ ∀ (ot : EncodedOriginalNativeRoles.OTFamily) (H u : ℕ),
      (∀ lam, let f := (ot.image lam).firstCircuit.val
        f.gates+f.wires+ot.keyWidth lam+2 ≤ H*(lam+1)^u) →
      ∃ C A j : ℕ, 16 ≤ C ∧ ∀ lam M, M ∈ band C (max 1 (u*sourceDegree t)) lam →
        ∃ red : NandArithmetic.Circuit (ot.keyWidth lam+1) (matrixWidth M),
          ConstantSeededMenu.MapComplete (ot.image lam).firstCircuit red ∧
          ConstantSeededMenu.MapSound (ot.image lam).firstCircuit red ∧
          red.gates ≤ A*(lam+1)^j := by
  obtain ⟨t,c,a,j,ht,baseMap⟩ := constructed_base
  let v := sourceDegree t
  refine ⟨t, ht, fun ot H u hsize => ?_⟩
  let C := max 16 (c*H^v)
  let d := max 1 (u*v)
  have hC : 16 ≤ C := le_max_left _ _
  refine ⟨C, a*H^j+3, u*j, hC, fun lam M hm => ?_⟩
  let f := (ot.image lam).firstCircuit
  let N := SupportPublicSource.index f.val t
  obtain ⟨base,legal,hi,hg,hyes,hno⟩ := baseMap _ _ f.val
  have compose (A e : ℕ) :
      A*(f.val.gates+f.val.wires+ot.keyWidth lam+2)^e ≤ A*H^e*(lam+1)^(u*e) := calc
    _ ≤ A*(H*(lam+1)^u)^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hsize lam) _)
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_assoc]
  have fit : N ≤ reductionIndexBound C d lam := (hi.trans (compose c v)).trans
    (Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
  have yes : ConstantSeededMenu.MapComplete f base := by
    intro key hk
    rw [ConstructedSourceMenu.mappedMatrix_eq]
    exact hyes key false ((SeededSourceMapCompatibility.member_iff_eval f key).mp hk)
  have no : ConstantSeededMenu.MapSound f base := by
    intro key hk
    rw [ConstructedSourceMenu.mappedMatrix_eq]
    exact hno key false (fun h => hk ((SeededSourceMapCompatibility.member_iff_eval f key).mpr h))
  obtain ⟨i,rfl⟩ := actualSize_surjective C d 1 lam M (band_subset C d lam hm)
  exact ⟨menuLift C d 1 lam N hC legal fit base i,
    SeededSourceMapMenu.menu_complete C d 1 lam N hC legal fit f base yes i,
    SeededSourceMapMenu.menu_sound C d 1 lam N hC legal fit f base no i, by
      simpa using menuLift_resource_bound C d 1 lam N (a*H^j) (u*j) hC legal fit base
        (hg.trans (compose a j)) i⟩

end NuSeal.NativePaddingDegree

#print axioms NuSeal.NativePaddingDegree.constructed_band
