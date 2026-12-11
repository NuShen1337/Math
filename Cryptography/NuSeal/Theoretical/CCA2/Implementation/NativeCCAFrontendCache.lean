import Theoretical.CCA2.Games.NativeCCAFrontend

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! Fixed-function agreement of actual cache rows and the original word
oracle interface. Repeated keys reuse the identical complete row; disabled
and decryption-only slots remain invisible. This does not yet prove the
complete native sampler's distribution equals the lazy Interaction law.
-/
namespace NuSeal.NativeCCA.FrontendCache
open EncodedOracleDAG ClassicalOracleBackend PublicOracleWiring

def flatBundle {ell r t : Nat} (b : InteractionLazy.Bundle (Fin ell → Bits r) (Bits t)) :
    OracleBundle.Bundle (ell*r) t := (Circuit.flattenBundle b.1,b.2)

def packet {p c ell t : Nat} (base : Primitive (p+1) c)
    (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t)) (seed : Bits ell) :
    Bits (CachedRowFactory.bundleWidth base ell t) := OracleBundle.encode (flatBundle (full seed))

def value {p c ell t : Nat} (base : Primitive (p+1) c) (pub : Bits p)
    (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t)) (seed : Bits ell) :
    Bits (valueWidth base ell t) := CachedRowFactory.value base pub seed (packet base full seed)

theorem value_bundle {p c ell t : Nat} (base : Primitive (p+1) c) (pub : Bits p)
    (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t)) (seed : Bits ell) :
    CachedRowFactory.decodeBundle base (value base pub full seed) = flatBundle (full seed) := by
  rw [value,CachedRowFactory.value_bundle,packet,OracleBundle.decode_encode]

theorem value_core {p c ell t : Nat} (base : Primitive (p+1) c) (pub : Bits p)
    (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t)) (seed : Bits ell) :
    CachedRowFactory.decodeCore base (value base pub full seed) =
      Circuit.flattenBundle (FrontendCodec.wordEncrypt base pub seed (full seed).1) := by
  have hg : packet base full seed ∘ OracleBundle.coinsIndex (ell*base.coins) t =
      Circuit.flattenBundle (full seed).1 :=
    congrArg Prod.fst (OracleBundle.decode_encode (flatBundle (full seed)))
  rw [value,CachedRowFactory.value_core,CachedRowFactory.core,hg,WordEncryption.primitive_run]
  rfl

def RowsAgree {p c ell t q : Nat} (base : Primitive (p+1) c) (pub : Bits p)
    (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t))
    (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) : Prop :=
  ∀ i, (rows i).1 = true → (rows i).2.2 = value base pub full (rows i).2.1

theorem selected_agrees {p c ell t q : Nat} (base : Primitive (p+1) c) (pub : Bits p)
    (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t)) (seed : Bits ell)
    (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) (hrows : RowsAgree base pub full rows) :
    PublicOracleCircuit.selected base true pub seed rows (packet base full seed) = value base pub full seed := by
  have hh : ∀ row ∈ (List.ofFn rows).reverse, row.1 = true → row.2.2 = value base pub full row.2.1 := by
    intro row hr
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hr)
    subst row
    exact hrows i
  change CacheAccess.reply true seed _ rows = _
  rw [CacheAccess.enabled_reply]
  cases hl : SparseCache.lookup (CacheHistory.visible (List.ofFn rows).reverse) seed with
  | none => rfl
  | some saved =>
    simp only [Option.getD_some]
    exact PublicOracleRefinement.lookup_predicate (fun k v => v = value base pub full k)
      (List.ofFn rows).reverse hh seed saved hl

theorem recorded_agrees {p c ell t q : Nat} (base : Primitive (p+1) c) (pub : Bits p)
    (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t)) (seed : Bits ell) (e : Bool)
    (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) (hrows : RowsAgree base pub full rows) :
    RowsAgree base pub full (CacheTransition.appendRows rows
      (e,seed,PublicOracleCircuit.selected base e pub seed rows (packet base full seed))) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [CacheTransition.appendRows,Fin.lastCases_last]
    intro he
    subst e
    exact selected_agrees base pub full seed rows hrows
  · simpa only [CacheTransition.appendRows,Fin.lastCases_castSucc] using hrows j

theorem blank_agrees {p c ell t q : Nat} (base : Primitive (p+1) c) (pub : Bits p)
    (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t))
    (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) (hrows : RowsAgree base pub full rows) :
    RowsAgree base pub full (CacheTransition.appendRows rows (FiveDomainCircuit.blankRow base ell t)) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [CacheTransition.appendRows,FiveDomainCircuit.blankRow]
  · simpa only [CacheTransition.appendRows,Fin.lastCases_castSucc] using hrows j

theorem public_reply {p c ell t q : Nat} (base : Primitive (p+1) c) (pub : Bits p)
    (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t)) (op : Domain) (seed : Bits ell) (masked : Bool)
    (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) (hrows : RowsAgree base pub full rows) :
    PublicOracleCircuit.projection base op masked
      (PublicOracleCircuit.selected base true pub seed rows (packet base full seed)) =
      Frontend.publicReply base op (Interaction.answer (InteractionLazy.oracles full)
        (PublicOracleRefinement.request op seed masked)) := by
  rw [selected_agrees base pub full seed rows hrows]
  have hv := value_bundle base pub full seed
  cases op <;> simp only [PublicOracleCircuit.projection,hv] <;> rfl

def flatEnc {p c ell : Nat} (base : Primitive (p+1) c) (pub : Bits p) (seed : Bits ell)
    (tape : Bits (ell*base.coins)) : Bits (ell*c) :=
  Circuit.flattenBundle (FrontendCodec.wordEncrypt base pub seed ((WordEncryption.flatEquiv ell base.coins).symm tape))

theorem source_row {p c ell t : Nat} (base : Primitive (p+1) c) (pub : Bits p)
    (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t)) (seed : Bits ell) :
    CachedRowFactory.tableRow base true (value base pub full seed) =
      TableLogic.sourceRow (flatEnc base pub) (FrontendCodec.flatOracles (InteractionLazy.oracles full)) seed := by
  have ht : (WordEncryption.flatEquiv ell base.coins).symm (Circuit.flattenBundle (full seed).1) =
      (full seed).1 := (WordEncryption.flatEquiv ell base.coins).symm_apply_apply (full seed).1
  simp only [CachedRowFactory.tableRow,value_bundle,value_core,flatBundle,
    TableLogic.sourceRow,flatEnc,FrontendCodec.flatOracles,InteractionLazy.oracles,ht]

theorem lookup_history {p c ell t : Nat} (base : Primitive (p+1) c) (pub : Bits p)
    (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t))
    (history : List (PriorityCircuit.Row ell (valueWidth base ell t)))
    (hagrees : ∀ row ∈ history, row.1 = true → row.2.2 = value base pub full row.2.1)
    (cipher : FrontendCodec.Cipher ell c t) :
    TableLogic.lookup (FrontendCodec.flatCipher cipher)
      (history.map (fun row => CachedRowFactory.tableRow base row.1 row.2.2)) =
      tableDecrypt (FrontendCodec.wordEncrypt base pub) (InteractionLazy.oracles full)
        ((CacheHistory.visible history).map Prod.fst) cipher := by
  have hl : TableLogic.lookup (FrontendCodec.flatCipher cipher)
      (history.map (fun row => CachedRowFactory.tableRow base row.1 row.2.2)) =
      TableLogic.lookup (FrontendCodec.flatCipher cipher)
        (((CacheHistory.visible history).map Prod.fst).map
          (TableLogic.sourceRow (flatEnc base pub) (FrontendCodec.flatOracles (InteractionLazy.oracles full)))) := by
    induction history with
    | nil => rfl
    | cons row rest ih =>
      have hh : ∀ r ∈ rest, r.1 = true → r.2.2 = value base pub full r.2.1 :=
        fun r hr => hagrees r (List.mem_cons_of_mem _ hr)
      rcases row with ⟨occupied,key,saved⟩
      cases occupied with
      | false =>
        simpa only [List.map_cons,TableLogic.lookup,TableLogic.rowMatches,CachedRowFactory.tableRow,
          Bool.false_and,Bool.false_eq_true,↓reduceIte,CacheHistory.visible] using ih hh
      | true =>
        have hv := hagrees (true,key,saved) (List.mem_cons_self) rfl
        change saved = value base pub full key at hv
        simp only [List.map_cons,CacheHistory.visible,↓reduceIte]
        rw [hv,source_row]
        simp only [TableLogic.lookup]
        split <;> simp only [ih hh]
  rw [hl,TableLogic.lookup_source]
  exact FrontendCodec.table_flat (FrontendCodec.wordEncrypt base pub) (InteractionLazy.oracles full) _ cipher

theorem decrypt_history {p c ell t : Nat} (base : Primitive (p+1) c) (pub : Bits p)
    (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t))
    (history : List (PriorityCircuit.Row ell (valueWidth base ell t)))
    (hagrees : ∀ row ∈ history, row.1 = true → row.2.2 = value base pub full row.2.1)
    (e phase : Bool) (challenge cipher : FrontendCodec.Cipher ell c t) :
    TableLogic.decrypt e phase (FrontendCodec.flatCipher challenge) (FrontendCodec.flatCipher cipher)
      (history.map (fun row => CachedRowFactory.tableRow base row.1 row.2.2)) =
      if e then Interaction.tableOracle (FrontendCodec.wordEncrypt base pub) (InteractionLazy.oracles full)
        (if phase then some challenge else none) ((CacheHistory.visible history).map Prod.fst) cipher else none := by
  have hl := lookup_history base pub full history hagrees cipher
  have he : FrontendCodec.flatCipher cipher = FrontendCodec.flatCipher challenge ↔ cipher = challenge :=
    FrontendCodec.flat_injective.eq_iff
  cases e with
  | false => simp [TableLogic.decrypt]
  | true =>
    cases phase with
    | false => simpa [TableLogic.decrypt,Interaction.tableOracle] using hl
    | true =>
      by_cases hc : cipher = challenge
      · subst cipher
        simp [TableLogic.decrypt,Interaction.tableOracle]
      · have hf : FrontendCodec.flatCipher cipher ≠ FrontendCodec.flatCipher challenge :=
          fun h => hc (he.mp h)
        simp [TableLogic.decrypt,Interaction.tableOracle,hf,Ne.symm hc,hl]

theorem native_public_run {p c ell t q : Nat} (base : Primitive (p+1) c) (pub : Bits p)
    (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t)) (op : Domain) (seed : Bits ell) (masked phase : Bool)
    (challenge : FrontendCodec.Cipher ell c t)
    (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) (hrows : RowsAgree base pub full rows) (synth : Bits 1) :
    (FiveDomainCircuit.primitive base ell t q (.inl op)).run
      (FiveDomainWiring.input base (.inl op) true (PublicOracleWiring.args op seed masked)
        (FiveDomainWiring.state base phase (FrontendCodec.flatCipher challenge) pub rows))
      (Fin.append (packet base full seed) synth) =
      Fin.append (Frontend.publicReply base op (Interaction.answer (InteractionLazy.oracles full)
        (PublicOracleRefinement.request op seed masked)))
        (FiveDomainWiring.state base phase (FrontendCodec.flatCipher challenge) pub
          (CacheTransition.appendRows rows (true,seed,value base pub full seed))) := by
  rw [FiveDomainCircuit.public_run,public_reply base pub full op seed masked rows hrows,
    selected_agrees base pub full seed rows hrows]

theorem native_decrypt_run {p c ell t q : Nat} (base : Primitive (p+1) c) (pub : Bits p)
    (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t)) (e phase : Bool)
    (challenge cipher : FrontendCodec.Cipher ell c t)
    (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) (hrows : RowsAgree base pub full rows) (synth : Bits 1) :
    (FiveDomainCircuit.primitive base ell t q (.inr ())).run
      (FiveDomainWiring.input base (.inr ()) e (FrontendCodec.encodeCipher cipher)
        (FiveDomainWiring.state base phase (FrontendCodec.flatCipher challenge) pub rows)) synth =
      Fin.append (TableLogic.encodeReply (if e then
        Interaction.tableOracle (FrontendCodec.wordEncrypt base pub) (InteractionLazy.oracles full)
          (if phase then some challenge else none)
          ((CacheHistory.visible (List.ofFn rows).reverse).map Prod.fst) cipher else none))
        (FiveDomainWiring.state base phase (FrontendCodec.flatCipher challenge) pub
          (CacheTransition.appendRows rows (FiveDomainCircuit.blankRow base ell t))) := by
  have hh : ∀ row ∈ (List.ofFn rows).reverse, row.1 = true → row.2.2 = value base pub full row.2.1 := by
    intro row hr
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hr)
    subst row
    exact hrows i
  have hm : (List.ofFn (fun i => CachedRowFactory.tableRow base (rows i).1 (rows i).2.2)).reverse =
      ((List.ofFn rows).reverse).map (fun row => CachedRowFactory.tableRow base row.1 row.2.2) := by
    rw [List.map_reverse,List.map_ofFn]
    rfl
  rw [FrontendCodec.encodeCipher,FiveDomainCircuit.decrypt_run,hm,
    decrypt_history base pub full (List.ofFn rows).reverse hh e phase challenge cipher]

end NuSeal.NativeCCA.FrontendCache
