import Theoretical.Hierarchy.Toda.TodaDecodeModel

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Decode

open RawSATBatch BinaryResidue BatchAdvice RawParityWitnessVerifierTM AdaptiveSATBlocks Function

variable {m n : Nat} {α β : Type}

theorem pair_onto {f : Reader m α} {g : Reader n β}
    (hf : Surjective f) (hg : Surjective g) : Surjective (pair f g) := by
  rintro ⟨a,b⟩
  obtain ⟨x,rfl⟩ := hf a
  obtain ⟨y,rfl⟩ := hg b
  exact ⟨Fin.addCases x y, by simp [pair,readPair]⟩

theorem rows_onto (k : Nat) {f : Reader n α} (hf : Surjective f) :
    Surjective (rows k f) := by
  intro u
  choose x hx using fun i => hf (u i)
  refine ⟨fun j => x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2, ?_⟩
  funext i
  refine Eq.trans (congrArg f ?_) (hx i)
  funext j
  simp [readTable]

theorem table_onto {width : Fin m → Nat} {T : Fin m → Type}
    {f : ∀ i, Reader (width i) (T i)} (hf : ∀ i, Surjective (f i)) :
    Surjective (table f) := by
  intro u
  choose x hx using fun i => hf i (u i)
  let e := finSigmaFinEquiv (n := width)
  let a (s : (i : Fin m) × Fin (width i)) := x s.1 s.2
  refine ⟨fun j => a (e.symm j), ?_⟩
  funext i
  change f i (fun j => a (e.symm (e ⟨i,j⟩))) = _
  simp only [Equiv.symm_apply_apply]
  exact hx i

theorem front_onto (h : m ≤ n) {f : Reader m α} (hf : Surjective f) :
    Surjective (front h f) := by
  intro u
  obtain ⟨x,rfl⟩ := hf u
  refine ⟨fun j => if h : j.val < m then x ⟨j.val,h⟩ else false, congrArg f ?_⟩
  funext i
  simp [padCoinPrefix]

theorem unary_onto (k : Nat) : Surjective (unary k) := by
  induction k with
  | zero => exact fun x => ⟨fun _ => false,Fin.ext (by simp [unary])⟩
  | succ k ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨fun _ => false, by simp [unary]⟩
    · obtain ⟨x,rfl⟩ := ih j
      exact ⟨Fin.cons true x, by simp [unary]⟩

theorem address_onto (k : Nat) : Surjective (address k) := by
  induction k with
  | zero =>
    rintro ⟨w,h⟩
    exact ⟨fun _ => false,Subtype.ext (List.eq_nil_of_length_eq_zero (by omega : w.length = 0)).symm⟩
  | succ k ih =>
    rintro ⟨w,h⟩
    by_cases short : w.length ≤ k
    · obtain ⟨x,hx⟩ := ih ⟨w,short⟩
      refine ⟨Fin.cons false x,Subtype.ext ?_⟩
      simp [address,hx]
    · have size : w.length = k+1 := by omega
      let x : Transcript (k+1) := fun i => w.get (Fin.cast size.symm i)
      have e : List.ofFn x = w := by
        apply List.ext_getElem
        · simp [size]
        · intro i hi hw
          rw [List.getElem_ofFn]
          rfl
      refine ⟨Fin.cons true x,Subtype.ext ?_⟩
      simpa only [address,Fin.cons_zero,ite_true,Fin.tail_cons] using e

theorem bits_onto (n : Nat) : Surjective (bits n) := surjective_id

theorem one_onto : Surjective one := fun b => ⟨fun _ => b,rfl⟩

attribute [local irreducible] selectedParityFieldWidth parityConstraints positions
  limit slots width parityRepeats

variable (A : PolynomialSATBatchDecision) (k : Nat)

theorem row_onto : Surjective (row A k) :=
  pair_onto (rows_onto _ (pair_onto (rows_onto _ (vectorCode _).symm.surjective)
    (rows_onto _ (bits_onto _)))) (unary_onto _)

theorem evidence_onto : Surjective (evidence A k) := by
  unfold evidence
  apply front_onto
  exact (pair_onto (rows_onto _ (bits_onto _)) (rows_onto _ (rows_onto _ (bits_onto _))))

theorem advice_onto : Surjective (advice A k) :=
  table_onto (fun i => row_onto A i.val)

theorem certificates_onto : Surjective (certificates A k) :=
  table_onto (fun i => evidence_onto A i.val)

theorem path_onto : Surjective (path A k) := by
  unfold path
  apply front_onto
  exact (pair_onto (unary_onto _) (rows_onto _ (pair_onto one_onto (certificates_onto A k))))

theorem claim_onto : Surjective (claim A k) := by
  unfold claim
  apply front_onto
  exact (pair_onto (advice_onto A k)
    (pair_onto (certificates_onto A k) (rows_onto _ (path_onto A k))))

theorem challenge_onto : Surjective (challenge A k) := by
  unfold challenge
  apply front_onto
  exact (pair_onto (address_onto _) (pair_onto (certificates_onto A k) (certificates_onto A k)))

theorem tapes_onto : Surjective (tapes A k) :=
  rows_onto _ (bits_onto _)

end NPOracle.TodaExistential.Timed.PaddedBatch.Decode
