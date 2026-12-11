import Theoretical.Hierarchy.H2.H2AssignmentOverlap

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable {b : Nat}

variable (A : PolynomialSATBatchDecision) {n : Nat}

/-- At a fixed slot the affine point carries exactly the entropy of the
direction. Sharing the simulator coins keeps the joint law at this slot. -/
def view (x : Transcript n) (u : Sample A n) (k : Fin (positions A n)) : Sample A n :=
  let ji : Fin (degree n + 1) × Fin (arity n * block A n) := finProdFinEquiv.symm k
  (affinePointCode (UniformLine.modulus n) x (selectedParityNodes n ji.1) u.1, u.2)

theorem view_equiv (x : Transcript n) (k : Fin (positions A n)) :
    ∃ e : Sample A n ≃ Sample A n, ∀ u, e u = view A x u k := by
  let ji : Fin (degree n + 1) × Fin (arity n * block A n) := finProdFinEquiv.symm k
  obtain ⟨f, hf⟩ := point_perm x ji.1
  exact ⟨Equiv.prodCongr f (Equiv.refl _), fun u => Prod.ext (hf _) rfl⟩

/-- A single clock applies to every input length, query, sampled row
and key. Only the key is fixed across samples. The program sees the
query and the coins in affine coordinates, never the unknown SAT bit. -/
structure Family where
  bits : Nat → Nat
  length : ∀ {X : Type} {s : X → List Bool} {N : X → Nat},
    Counts s N → Counts s (fun z => bits (N z))
  generate : ∀ n, Transcript (bits n) → Fin (positions A n) →
    List Bool → Sample A n → Assignment A n
  timed : ∀ {X : Type} {s : X → List Bool} {N : X → Nat}, Counts s N →
    ∀ (x : ∀ z, Transcript (N z)), Writes s (fun z => List.ofFn (x z)) →
    ∀ (r : ∀ z, Transcript (rowBits A (N z))), Writes s (fun z => List.ofFn (r z)) →
    ∀ (i : ∀ z, Fin (trials A (N z))), Counts s (fun z => (i z).val) →
    ∀ (k : ∀ z, Fin (positions A (N z))), Counts s (fun z => (k z).val) →
    ∀ (a : ∀ z, Transcript (bits (N z))), Writes s (fun z => List.ofFn (a z)) →
      Writes s (fun z =>
        let u := (Decode.row A (N z) (r z)).1 (i z)
        List.ofFn (generate (N z) (a z) (k z) (occurrence A (N z) (x z) u (k z))
          (view A (x z) u (k z))))

namespace Family

def constant : Family A where
  bits n := width A (limit n)
  length hn := width_writer A (limit_writer hn)
  generate _ a _ _ _ := a
  timed _ _ _ _ _ _ _ _ _ _ ha := ha

variable {A} (G : Family A)

abbrev Key (n : Nat) := Transcript (G.bits n)
abbrev Bank (n b : Nat) := Transcript (b * G.bits n)

def propose (x : Transcript n) (u : Sample A n) (k : Fin (positions A n))
    (a : G.Key n) : Assignment A n :=
  G.generate n a k (occurrence A n x u k) (view A x u k)

def candidates (x : Transcript n) (u : Sample A n) (k : Fin (positions A n))
    (bank : G.Bank n b) : Pool A n b :=
  tableEquiv b _ fun i => G.propose x u k (readTable bank i)

theorem read_candidates (x : Transcript n) (u : Sample A n) (k : Fin (positions A n))
    (bank : G.Bank n b) (i : Fin b) :
    readTable (G.candidates x u k bank) i = G.propose x u k (readTable bank i) :=
  readTable_tableEquiv _ _

theorem constant_candidates (x : Transcript n) (u : Sample A n) (k : Fin (positions A n))
    (pool : Pool A n b) : (constant A).candidates x u k pool = pool := by
  funext j
  obtain ⟨⟨i, t⟩, rfl⟩ := finProdFinEquiv.surjective j
  exact congrFun ((constant A).read_candidates x u k pool i) t

def mask (x : Transcript n) (u : Sample A n) (bank : G.Bank n b) :
    Transcript (positions A n) :=
  fun k => hit (G.candidates x u k bank) (occurrence A n x u k)

def response (x : Transcript n) (row : Row A n) (bank : G.Bank n b) : Evidence A n :=
  (fun i => G.mask x (row.1 i) bank,
    fun i k => answer (G.candidates x (row.1 i) k bank) (occurrence A n x (row.1 i) k))

def vote (x : Transcript n) (u : Sample A n) (bank : G.Bank n b) : Bool :=
  prediction A n x u (G.mask x u bank)

theorem constant_response (x : Transcript n) (row : Row A n) (pool : Pool A n b) :
    (constant A).response x row pool = Search.response A x row pool := by
  refine Prod.ext (funext fun i => funext fun k => ?_) (funext fun i => funext fun k => ?_)
  · change (constant A).mask x (row.1 i) pool k = Search.mask A x (row.1 i) pool k
    simp only [mask, Search.mask, constant_candidates]
  · simp only [response, Search.response, constant_candidates]

/-- All selected SAT assignments are valid. Only the count and the vote remain. -/
theorem response_check (x : Transcript n) (row : Row A n) (bank : G.Bank n b) (g : Bool) :
    check A n x row g (G.response x row bank) = true ↔
      row.2.val ≤ countBits (fun j : Fin (trials A n * positions A n) =>
        (G.response x row bank).1 (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) ∧
      trials A n < 2 * countBits (fun i => G.vote x (row.1 i) bank == g) := by
  simp only [check, checkSATCertificates, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr (and_iff_right ?_) Iff.rfl
  rw [List.all_eq_true]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, id_eq, Bool.or_eq_true,
    Bool.not_eq_true', response, mask]
  intro j
  exact or_iff_not_imp_left.mpr fun h => answer_valid _ _ (Bool.eq_true_of_not_eq_false h)

section Clock

variable {X : Type} {s : X → List Bool} {B N : X → Nat}

theorem candidates_writer (hn : Counts s N) (hb : Counts s B)
    (x : ∀ z, Transcript (N z)) (hx : Writes s (fun z => List.ofFn (x z)))
    (r : ∀ z, Transcript (rowBits A (N z))) (hr : Writes s (fun z => List.ofFn (r z)))
    (bank : ∀ z, G.Bank (N z) (B z)) (hp : Writes s (fun z => List.ofFn (bank z)))
    (i : ∀ z, Fin (trials A (N z))) (hi : Counts s (fun z => (i z).val))
    (k : ∀ z, Fin (positions A (N z))) (hk : Counts s (fun z => (k z).val)) :
    Writes s (fun z => List.ofFn
      (G.candidates (x z) ((Decode.row A (N z) (r z)).1 (i z)) (k z) (bank z))) := by
  let W := fun z => width A (limit (N z))
  let K := fun z => B z * W z
  have hw := width_writer A (limit_writer hn)
  apply Writes.digits (hb.mul hw)
  let p := fun z : Rows K => (finProdFinEquiv.symm z.2 : Fin (B z.1) × Fin (W z.1))
  have hi' : Counts (rowInput s K) (fun z => (p z).1.val) := (Counts.column s K).div (hw.row K)
  have hj' : Counts (rowInput s K) (fun z => (p z).2.val) := (Counts.column s K).mod (hw.row K)
  have key := Writes.subrow ((G.length hn).row K) (bits := fun z => bank z.1)
    (hp.row K) (fun z => (p z).1) hi'
  have gen := G.timed (hn.row K) (fun z => x z.1) (hx.row K) (fun z => r z.1)
    (hr.row K) (fun z => i z.1) (hi.row K) (fun z => k z.1) (hk.row K) _ key
  refine (Tests.digit gen (fun z => (p z).2) hj').same fun z => ?_
  rfl

theorem response_writer (hn : Counts s N) (hb : Counts s B)
    (x : ∀ z, Transcript (N z)) (hx : Writes s (fun z => List.ofFn (x z)))
    (r : ∀ z, Transcript (rowBits A (N z))) (hr : Writes s (fun z => List.ofFn (r z)))
    (bank : ∀ z, G.Bank (N z) (B z)) (hp : Writes s (fun z => List.ofFn (bank z)))
    (i : ∀ z, Fin (trials A (N z))) (hi : Counts s (fun z => (i z).val)) :
    Writes s (fun z => List.ofFn ((G.response (x z) (Decode.row A (N z) (r z)) (bank z)).1 (i z))) ∧
    ∀ k : ∀ z, Fin (positions A (N z)), Counts s (fun z => (k z).val) →
      Writes s (fun z => List.ofFn ((G.response (x z) (Decode.row A (N z) (r z)) (bank z)).2 (i z) (k z))) := by
  let q := fun z => positions A (N z)
  have hw := width_writer A (limit_writer hn)
  constructor
  · apply Writes.digits (positions_writer A hn)
    have u := occurrence_writer A (hn.row q) (fun z => x z.1) (hx.row q)
      (fun z => r z.1) (hr.row q) (fun z => i z.1) (hi.row q) (fun z => z.2) (Counts.column s q)
    have data := G.candidates_writer (hn.row q) (hb.row q) (fun z => x z.1) (hx.row q)
      (fun z => r z.1) (hr.row q) (fun z => bank z.1) (hp.row q)
      (fun z => i z.1) (hi.row q) (fun z => z.2) (Counts.column s q)
    exact hit_writer (hb.row q) (hw.row q) data u (fun _ => size A _ _ _ _)
  · intro k hk
    have u := occurrence_writer A hn x hx r hr i hi k hk
    have data := G.candidates_writer hn hb x hx r hr bank hp i hi k hk
    exact answer_writer hb hw data u (fun _ => size A _ _ _ _)

def majority (x : Transcript n) (row : Row A n) (bank : G.Bank n b) : Bool :=
  decide (trials A n < 2 * countBits (fun i => G.vote x (row.1 i) bank))

theorem majority_writer (hn : Counts s N) (hb : Counts s B)
    (x : ∀ z, Transcript (N z)) (hx : Writes s (fun z => List.ofFn (x z)))
    (r : ∀ z, Transcript (rowBits A (N z))) (hr : Writes s (fun z => List.ofFn (r z)))
    (bank : ∀ z, G.Bank (N z) (B z)) (hp : Writes s (fun z => List.ofFn (bank z))) :
    Tests s (fun z => G.majority (x z) (Decode.row A (N z) (r z)) (bank z)) := by
  let t := fun z => trials A (N z)
  have ht := copies_writer A hn
  have hi := Counts.column s t
  have maskTime := (G.response_writer (hn.row t) (hb.row t) (fun z => x z.1) (hx.row t)
    (fun z => r z.1) (hr.row t) (fun z => bank z.1) (hp.row t) (fun z => z.2) hi).1
  have v := prediction_writer A (hn.row t) (fun z => x z.1) (hx.row t)
    (fun z => r z.1) (hr.row t) (fun z => z.2) hi _ maskTime
  exact ht.lt ((Counts.constant _ 2).mul (Counts.bits ht
    (fun z i => G.vote (x z) ((Decode.row A (N z) (r z)).1 i) (bank z)) v))

end Clock

end Family
end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search
