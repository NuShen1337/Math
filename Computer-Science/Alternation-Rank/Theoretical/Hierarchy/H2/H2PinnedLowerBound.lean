import Theoretical.Semantic.SemanticGraphE3
import Theoretical.Hierarchy.H2.H2PinnedCoverage

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Pinned

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks H2Lowness ThresholdEncoding

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable {n : Nat} (B : PolynomialSATBatchDecision)

open Family

theorem enough (starts : Starts B) (n : Nat) : n ≤ seeds B n ∧ n ≤ width B (limit n) := by
  obtain ⟨fit, _⟩ := starts
  have b := sizes (n := n) (fun _ => true) (fun _ _ => 0) 0 (column n)
  have le : n ≤ limit n := b.1.trans b.2
  exact ⟨le.trans (fit _), by unfold width; omega⟩

/-- A fixed direction and key determine the first n proposed bits,
even if the remaining proposed bits use the whole random tape. -/
def Blind (G : Family B) (n : Nat) :=
  ∀ (d : Dir n) (a : G.Key n) (r t : Random B n) (j : Fin (width B (limit n))),
    j.val < n → G.propose (fun _ => true) (d,r) (firstSlot B n) a j =
      G.propose (fun _ => true) (d,t) (firstSlot B n) a j

theorem blind_constant (n : Nat) : Blind B (constant B) n := fun _ _ _ _ _ _ => rfl

private theorem window {x y z : List Bool} {j : Nat} (hj : j < x.length) :
    (x ++ y)[j % (x ++ y).length]?.getD false = (x ++ z)[j % (x ++ z).length]?.getD false := by
  rw [Nat.mod_eq_of_lt (show j < (x ++ y).length by simp only [List.length_append]; omega),
    Nat.mod_eq_of_lt (show j < (x ++ z).length by simp only [List.length_append]; omega),
    List.getElem?_append_left hj, List.getElem?_append_left hj]

private theorem prefix_true (starts : Starts B) (d : Dir n) (r : Random B n) (j : Nat)
    (hj : j < n) : (occurrence B n (fun _ => true) (d,r) (firstSlot B n))[j]?.getD false = true := by
  obtain ⟨_, eq⟩ := read_slot B starts (fun _ => true) d r 0 (column n) (rep n)
  rw [firstSlot, eq]
  exact pin_prefix _ ⟨j, hj.trans_le (sizes _ _ _ _).1⟩

private theorem tape_first (d : Dir n) (r t : Random B n) (j : Nat) (hj : j < n) :
    let read (v : Sample B n) := (Family.tape B v)[j % (Family.tape B v).length]?.getD false
    read (view B (fun _ => true) (d,r) (firstSlot B n)) =
      read (view B (fun _ => true) (d,t) (firstSlot B n)) := by
  dsimp only [Family.tape, view]
  refine window ?_
  rw [List.length_ofFn]
  exact hj.trans_le (Nat.le_mul_of_pos_right n (column n).pos)

private def masked {w : Nat} (k : Nat) (q t : List Bool) (a : Transcript w) : Transcript w :=
  fun j => Bool.xor (a j) (Bool.xor (q[j.val]?.getD false) (t[(j.val + k) % t.length]?.getD false))

private theorem masked_eq {w : Nat} (a : Transcript w) (j : Fin w) (k : Nat)
    (q q' t t' : List Bool) (hk : k = 0) (hu : q[j.val]?.getD false = true)
    (hv : q'[j.val]?.getD false = true)
    (ht : t[j.val % t.length]?.getD false = t'[j.val % t'.length]?.getD false) :
    masked k q t a j = masked k q' t' a j := by
  simp only [masked, hk, Nat.add_zero, hu, hv, ht]

private theorem sample_eq (a : Assignment B n) (u : Sample B n) (k : Fin (positions B n)) :
    (sampled B).propose (fun _ => true) u k a =
      masked k.val (occurrence B n (fun _ => true) u k)
        (Family.tape B (view B (fun _ => true) u k)) a := rfl

theorem blind_sampled (starts : Starts B) (n : Nat) : Blind B (sampled B) n := by
  intro d a r t j hj
  rw [sample_eq B a (d,r) (firstSlot B n), sample_eq B a (d,t) (firstSlot B n)]
  exact masked_eq a j _ _ _ _ _ (slot_zero (n := n) B) (prefix_true B starts d r _ hj)
    (prefix_true B starts d t _ hj) (tape_first B d r t _ hj)

private theorem one_rep {m l c : Nat} (le : m ≤ l) (i : Fin c) (hi : i.val = 0) (y : Transcript m) :
    2 ^ m * eventCount (Fin c → Transcript l) (fun r => padCoinPrefix le (r i) = y) ≤
      Fintype.card (Fin c → Transcript l) := by
  have cap := le.trans (Nat.le_mul_of_pos_left l i.pos)
  have h := RandomQuery.prefix_bound cap (fun x => x = y) (2 ^ m)
    (by
      simp [eventCount, Transcript]
      exact Finset.card_le_one.mpr fun _ ha _ hb =>
        (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have eq (r : Fin c → Transcript l) :
      padCoinPrefix cap (tableEquiv _ _ r) = padCoinPrefix le (r i) := by
    have he := readTable_tableEquiv r i
    funext j
    refine Eq.trans ?_ (congrFun he (Fin.castLE le j))
    unfold padCoinPrefix AdaptiveSATBlocks.readTable
    apply congrArg (tableEquiv _ _ r)
    apply Fin.ext
    simp [finProdFinEquiv, hi]
  rw [← eventCount_equiv (tableEquiv c l), ← Fintype.card_congr (tableEquiv c l)] at h
  simpa only [eq] using h

variable {B} {G : Family B}

private theorem trim_eq {m w l : Nat} (a : n ≤ m) (b : m ≤ w) (c : m ≤ l)
    (y : Transcript w) (r : Transcript l) (h : padCoinPrefix b y = padCoinPrefix c r) :
    padCoinPrefix (a.trans b) y = padCoinPrefix (a.trans c) r := by
  funext j
  exact congrFun h (Fin.castLE a j)

private theorem forced (starts : Starts B) (u : Sample B n)
    (y : Assignment B n) (yes : valid B (u,firstSlot B n) y) :
    padCoinPrefix (enough B starts n).2 y =
      padCoinPrefix (enough B starts n).1 (u.2 (rep n)) := by
  obtain ⟨d, r⟩ := u
  obtain ⟨le, eq⟩ := read_slot B starts (fun _ => true) d r 0 (column n) (rep n)
  have big := size B n (fun _ => true) (d,r) (firstSlot B n)
  change (paddedCircuit _ (occurrence B n (fun _ => true) (d,r) (firstSlot B n))).eval y = true at yes
  rw [firstSlot, eq] at yes big
  have e := (pin_eval _ _ ((pin_le _).trans big)).mp yes
  exact trim_eq (sizes (fun _ => true) d 0 (column n)).1 ((pin_le _).trans big) le y _ e

theorem blind_bound (starts : Starts B) (blind : Blind B G n) (a : G.Key n) :
    2 ^ n * eventCount (Sample B n) (fun u => G.covers a (u,firstSlot B n)) ≤
      Fintype.card (Sample B n) := by
  rw [eventCount_pair, Finset.mul_sum, Fintype.card_prod]
  refine le_trans (Finset.sum_le_sum (g := fun _ => Fintype.card (Random B n)) ?_) (by simp)
  intro d _
  let y := padCoinPrefix (enough B starts n).2
    (G.propose (fun _ => true) (d,fun _ _ => false) (firstSlot B n) a)
  refine le_trans (Nat.mul_le_mul_left _ (eventCount_mono ?_))
    (one_rep (enough B starts n).1 (rep n) rfl y)
  intro r h
  refine (forced starts (d,r) _ h).symm.trans ?_
  funext j
  exact blind d a r _ _ j.isLt

theorem bounded_bank {b t : Nat} (starts : Starts B)
    (per : ∀ a : G.Key n, 2 ^ n * eventCount (Sample B n)
      (fun u => G.covers a (u,firstSlot B n)) ≤ t * Fintype.card (Sample B n))
    (bank : G.Bank n b)
    (small : scale B n * eventCount _ (G.leftOver bank) ≤ Fintype.card (Sample B n)) :
    2 ^ n ≤ 2 * (b * t) := by
  let H (i : Fin b) (u : Sample B n) :=
    G.covers (AdaptiveSATBlocks.readTable bank i) (u,firstSlot B n)
  let P (u : Sample B n) := ∃ i, H i u
  have top : 2 ^ n * eventCount _ P ≤ (b * t) * Fintype.card (Sample B n) := by
    refine (Nat.mul_le_mul_left _ (eventCount_union_fin H)).trans ?_
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ => per
      (AdaptiveSATBlocks.readTable bank i)).trans_eq (by simp [mul_assoc])
  have bot : eventCount _ (fun u => ¬ P u) ≤ eventCount _ (G.leftOver bank) := by
    conv_rhs => rw [← eventCount_equiv (Equiv.prodComm _ _) (G.leftOver bank), eventCount_pair]
    refine le_trans (eventCount_mono ?_) (Finset.single_le_sum
      (f := fun k => eventCount (Sample B n) (fun u => G.leftOver bank (u,k)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (firstSlot B n)))
    exact fun u h => ⟨⟨_, copied B starts (fun _ => true) u 0 (column n) (rep n)⟩, h⟩
  have le : 2 * eventCount _ (G.leftOver bank) ≤ Fintype.card (Sample B n) :=
    le_trans (Nat.mul_le_mul_right _ (by unfold scale; omega)) small
  have many := eventCount_compl P
  have half : Fintype.card (Sample B n) ≤ 2 * eventCount _ P := by omega
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Sample B n))
  rw [mul_assoc]
  exact le_trans (Nat.mul_le_mul_left _ half) (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ top)

theorem blind_bank {b : Nat} (starts : Starts B) (blind : Blind B G n)
    (bank : G.Bank n b)
    (small : scale B n * eventCount _ (G.leftOver bank) ≤ Fintype.card (Sample B n)) :
    2 ^ n ≤ 2 * b := by
  simpa only [mul_one] using bounded_bank (G := G) (t := 1) starts
    (fun a => by rw [one_mul]; exact blind_bound starts blind a) bank small

theorem no_rate_of_bound (starts : Starts B) (W : Polynomial Nat)
    (per : ∀ n (a : G.Key n), 2 ^ n * eventCount (Sample B n)
      (fun u => G.covers a (u,firstSlot B n)) ≤ W.eval n * Fintype.card (Sample B n))
    (P : Polynomial Nat) (cut : Nat) : ∃ n ≥ cut, ¬ G.rate n (P.eval n) := by
  by_contra! good
  obtain ⟨Q, ok⟩ := H2Closure.bank_of_eventual_rate G P cut good
  obtain ⟨k, big⟩ := SemanticGraph.poly_lt_two_pow (C 8 * (Q * W))
  let n := max k cut
  obtain ⟨bank, small⟩ := ok n (le_max_right _ _)
  have hi := bounded_bank starts (per n) bank small
  have lo := big n (le_max_left _ _)
  rw [eval_mul, eval_mul, eval_C, pow_add] at lo
  omega

theorem no_eventual_rate (starts : Starts B) (blind : ∀ n, Blind B G n)
    (P : Polynomial Nat) (cut : Nat) : ∃ n ≥ cut, ¬ G.rate n (P.eval n) :=
  no_rate_of_bound (G := G) starts 1
    (fun m a => by rw [eval_one, one_mul]; exact blind_bound starts (blind m) a) P cut

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Pinned

namespace NPOracle.H2Closure

open BitOracleTime RawSATBatch TodaExistential.Timed BitOracleCount Polynomial
open PaddedBatch PaddedBatch.Uniform PaddedBatch.Uniform.Search
open PaddedBatch.Uniform.Search.Pinned

/-- Accuracy alone cannot force polynomial coverage for the fixed
or XOR proposals on every implementation. The verified coin proposal
recovers every added slot of the very same machine. -/
theorem parity_pinned_batch (h : InBPPNPBatch parityLanguage) :
    ∃ B : PolynomialSATBatchDecision, Accurate B ∧
      (∀ (P : Polynomial Nat) (cut : Nat), ∃ n ≥ cut, ¬ (Family.constant B).rate n (P.eval n)) ∧
      (∀ (P : Polynomial Nat) (cut : Nat), ∃ n ≥ cut, ¬ (Family.sampled B).rate n (P.eval n)) ∧
      (∀ n, (withCoins (Family.sampled B)).rate n
        (2 ^ Family.inputLimit (width B (limit n)))) ∧
      Starts B := by
  obtain ⟨A, acc, _⟩ := parity_advice h
  obtain ⟨B, ok, start⟩ := prepend A acc
  exact ⟨B, ok, no_eventual_rate start (blind_constant B),
    no_eventual_rate start (blind_sampled B start), coins_wire_rate B,
    start⟩

end NPOracle.H2Closure
