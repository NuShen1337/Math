import Theoretical.Games.GameComplexityG3Model
import Theoretical.Games.GameComplexityG1
import Paper.OptimalCertifiedRank

/-! Core semantic proofs for G3: `probe_forces_core`, `probe_H0_respects`,
`probe_canonical_zero`, general lower bound `A(G, g) ≤ μ(F*, v_t)`, exact
equality `μ = A = 2k` under `Separated`, instantiation on G1 compiled games,
the 3-bit single-node counterexample (`A = 2`, `μ ≥ 4`), and exact `μ = A`
for the non-single-node wrapper `probeSystemNoLast` (§16, G.4). -/

namespace NPOracle.GameComplexity

/-! ### 1. Basic `probeWidth` and `probeMode` arithmetic -/

theorem probeWidth_pos (q : Nat) : 1 ≤ probeWidth q := le_max_left 1 _

private theorem binaryValue_zero (n : Nat) : binaryValue (zeroTranscript n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => change 0 + binaryValue (zeroTranscript n) = 0; omega

theorem probeMode_pos (q i j : Nat) (b : Bool) : 0 < probeMode q i j b := by
  unfold probeMode; omega

theorem probeMode_lt (q i j : Nat) (b : Bool) (hi : i < q) (hj : j < q) :
    probeMode q i j b < 2 ^ probeWidth q := by
  have h1 : i * q + j < q * q := by
    have : (i + 1) * q ≤ q * q := Nat.mul_le_mul_right q hi
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have h2 : probeMode q i j b ≤ 2 * q * q := by
    unfold probeMode; cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; nlinarith)
  have h3 : 2 * q * q + 1 ≤ 2 ^ Nat.clog 2 (2 * q * q + 1) := Nat.le_pow_clog (by decide) _
  have h4 : 2 ^ Nat.clog 2 (2 * q * q + 1) ≤ 2 ^ probeWidth q :=
    Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  omega

theorem probeMode_inj {q i₁ j₁ i₂ j₂ : Nat} {b₁ b₂ : Bool} (hj₁ : j₁ < q) (hj₂ : j₂ < q)
    (h : probeMode q i₁ j₁ b₁ = probeMode q i₂ j₂ b₂) : i₁ = i₂ ∧ j₁ = j₂ ∧ b₁ = b₂ := by
  unfold probeMode at h
  have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at h ⊢ <;> omega
  subst hb
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) hj₁
  have hm : i₁ * q + j₁ = i₂ * q + j₂ := by omega
  have hi : i₁ = i₂ := by
    have e1 : (i₁ * q + j₁) / q = i₁ := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hj₁, Nat.zero_add]
    have e2 : (i₂ * q + j₂) / q = i₂ := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hj₂, Nat.zero_add]
    rw [← e1, ← e2, hm]
  subst hi
  exact ⟨rfl, by omega, rfl⟩

/-! ### 2. Mode forcing: every RV graph contains core `G` -/

theorem probe_forces_core_noLast {q : Nat} (G : SignedDAG q) {H : SignedDAG (probeWidth q + q)}
    (hRV : RelativeValid H (probeSystemNoLast G)) (i : Fin q) (j : Fin i.val) :
    let h := probeWidth q
    let ci : Fin (h + q) := ⟨h + i.val, by omega⟩
    let cj : Fin ci.val := ⟨h + j.val, by dsimp [ci]; omega⟩
    (G.pos i j → H.pos ci cj) ∧ (G.neg i j → H.neg ci cj) := by
  let h := probeWidth q
  let ci : Fin (h + q) := ⟨h + i.val, by omega⟩
  let cj : Fin ci.val := ⟨h + j.val, by dsimp [ci]; omega⟩
  let makeTrace (isPos bit : Bool) : Transcript (h + q) := fun k =>
    if hk : k.val < h then binaryTranscript h (probeMode q i.val j.val isPos) ⟨k.val, hk⟩
    else decide (k.val = h + j.val) && bit
  have hMode (isPos bit : Bool) :
      binaryValue (fun t : Fin h => makeTrace isPos bit ⟨t.val, by omega⟩) = probeMode q i.val j.val isPos := by
    have heq : (fun t : Fin h => makeTrace isPos bit ⟨t.val, by omega⟩) =
        binaryTranscript h (probeMode q i.val j.val isPos) := funext fun t => by simp [makeTrace, t.isLt]
    rw [heq, binaryValue_encode, Nat.mod_eq_of_lt (probeMode_lt q i.val j.val isPos i.isLt (j.isLt.trans i.isLt))]
  have hCert (isPos bit : Bool) : CertifiedBefore (probeSystemNoLast G) (makeTrace isPos bit) ci.val := by
    intro k hk htk
    unfold probeSystemNoLast
    by_cases hkh : k.val < h
    · simp only [show k.val < probeWidth q from hkh, ↓reduceDIte]
    · simp only [show ¬ k.val < probeWidth q from hkh, ↓reduceDIte]
      have hkeq : k.val = h + j.val := by
        simp [makeTrace, hkh] at htk; exact htk.1
      unfold history
      constructor <;> intro j' _ hm
      · rw [hMode isPos bit] at hm
        have hinj := (probeMode_inj (j'.isLt.trans (by dsimp [h]; omega)) (j.isLt.trans i.isLt) hm.symm).1
        have := j.isLt; dsimp [ci, h] at hkeq hk hinj; omega
      · rw [hMode isPos bit] at hm
        have hinj := (probeMode_inj (j'.isLt.trans (by dsimp [h]; omega)) (j.isLt.trans i.isLt) hm.symm).1
        have := j.isLt; dsimp [ci, h] at hkeq hk hinj; omega
  have hDiff (isPos : Bool) (u : Fin ci.val) (hu : u ≠ cj) :
      history (makeTrace isPos true) ci u = history (makeTrace isPos false) ci u := by
    have hune : u.val ≠ h + j.val := fun e => hu (Fin.ext e)
    unfold history makeTrace
    by_cases h : u.val < h <;> simp [h, hune]
  constructor
  · intro hpos
    by_contra hnp
    have hle : LocalLE H ci (history (makeTrace true true) ci) (history (makeTrace true false) ci) := by
      intro u
      by_cases hu : u = cj
      · subst hu
        refine ⟨fun hp => (hnp hp).elim, fun _ hf => by simp [history, makeTrace, cj] at hf⟩
      · rw [hDiff true u hu]; exact ⟨fun _ a => a, fun _ a => a⟩
    have htrue : probeSystemNoLast G ci (history (makeTrace true true) ci) := by
      unfold probeSystemNoLast history
      simp only [show ¬ ci.val < probeWidth q by dsimp [ci, h]; omega, ↓reduceDIte]
      rw [hMode true true]
      constructor <;> intro j' _ hm
      · have hinj := probeMode_inj (j'.isLt.trans (by dsimp [ci, h]; omega)) (j.isLt.trans i.isLt) hm.symm
        simp [makeTrace, h, hinj.2.1]
      · have hinj := probeMode_inj (j'.isLt.trans (by dsimp [ci, h]; omega)) (j.isLt.trans i.isLt) hm.symm
        cases hinj.2.2
    have hres := hRV ci (makeTrace true true) (makeTrace true false) (hCert true true) (hCert true false) hle htrue
    unfold probeSystemNoLast history at hres
    simp only [show ¬ ci.val < probeWidth q by dsimp [ci, h]; omega, ↓reduceDIte] at hres
    rw [hMode true false] at hres
    have hval := hres.1 ⟨j.val, by dsimp [ci, h]; omega⟩
      (by
        have hEq : (⟨ci.val - probeWidth q, by dsimp [ci, h]; omega⟩ : Fin q) = i := Fin.ext (by dsimp [ci, h]; omega)
        have hpos_cast : ∀ (a b : Fin q) (h1 : a = b) (u : Fin a.val) (v : Fin b.val), u.val = v.val → G.pos b v → G.pos a u := by
          intro a b h1 u v huv hp; subst h1; rwa [show u = v from Fin.ext huv]
        exact hpos_cast _ i hEq _ j rfl hpos)
      (by dsimp [ci, h]; rw [Nat.add_sub_cancel_left])
    simp [makeTrace, h] at hval
  · intro hneg
    by_contra hnn
    have hle : LocalLE H ci (history (makeTrace false false) ci) (history (makeTrace false true) ci) := by
      intro u
      by_cases hu : u = cj
      · subst hu
        refine ⟨fun _ hf => by simp [history, makeTrace, cj] at hf, fun hn => (hnn hn).elim⟩
      · rw [hDiff false u hu]; exact ⟨fun _ a => a, fun _ a => a⟩
    have htrue : probeSystemNoLast G ci (history (makeTrace false false) ci) := by
      unfold probeSystemNoLast history
      simp only [show ¬ ci.val < probeWidth q by dsimp [ci, h]; omega, ↓reduceDIte]
      rw [hMode false false]
      constructor <;> intro j' _ hm
      · have hinj := probeMode_inj (j'.isLt.trans (by dsimp [ci, h]; omega)) (j.isLt.trans i.isLt) hm.symm
        cases hinj.2.2
      · have hinj := probeMode_inj (j'.isLt.trans (by dsimp [ci, h]; omega)) (j.isLt.trans i.isLt) hm.symm
        simp [makeTrace, h, hinj.2.1]
    have hres := hRV ci (makeTrace false false) (makeTrace false true) (hCert false false) (hCert false true) hle htrue
    unfold probeSystemNoLast history at hres
    simp only [show ¬ ci.val < probeWidth q by dsimp [ci, h]; omega, ↓reduceDIte] at hres
    rw [hMode false true] at hres
    have hval := hres.2 ⟨j.val, by dsimp [ci, h]; omega⟩
      (by
        have hEq : (⟨ci.val - probeWidth q, by dsimp [ci, h]; omega⟩ : Fin q) = i := Fin.ext (by dsimp [ci, h]; omega)
        have hneg_cast : ∀ (a b : Fin q) (h1 : a = b) (u : Fin a.val) (v : Fin b.val), u.val = v.val → G.neg b v → G.neg a u := by
          intro a b h1 u v huv hn; subst h1; rwa [show u = v from Fin.ext huv]
        exact hneg_cast _ i hEq _ j rfl hneg)
      (by dsimp [ci, h]; rw [Nat.add_sub_cancel_left])
    simp [makeTrace, h] at hval

theorem probe_forces_core {q : Nat} (G : SignedDAG q) (g : Transcript q → Bool)
    {H : SignedDAG (probeWidth q + q + 1)} (hRV : RelativeValid H (probeSystem G g))
    (i : Fin q) (j : Fin i.val) :
    let h := probeWidth q
    let ci : Fin (h + q + 1) := ⟨h + i.val, by omega⟩
    let cj : Fin ci.val := ⟨h + j.val, by dsimp [ci]; omega⟩
    (G.pos i j → H.pos ci cj) ∧ (G.neg i j → H.neg ci cj) := by
  let H' : SignedDAG (probeWidth q + q) :=
    ⟨fun a b => H.pos a.castSucc b, fun a b => H.neg a.castSucc b⟩
  have hRV' : RelativeValid H' (probeSystemNoLast G) := by
    intro k x y hx hy hle hfx
    let x' : Transcript (probeWidth q + q + 1) := Fin.snoc (α := fun _ => Bool) x false
    let y' : Transcript (probeWidth q + q + 1) := Fin.snoc (α := fun _ => Bool) y false
    have hsnoc : ∀ (z : Transcript (probeWidth q + q)) (idx : Nat) (hi : idx < probeWidth q + q),
        Fin.snoc (α := fun _ => Bool) z false ⟨idx, by omega⟩ = z ⟨idx, hi⟩ := fun z idx hi => by
      simp [Fin.snoc, hi]
    have hcb : ∀ (z : Transcript (probeWidth q + q)), CertifiedBefore (probeSystemNoLast G) z k.val →
        CertifiedBefore (probeSystem G g) (Fin.snoc (α := fun _ => Bool) z false) k.castSucc.val := by
      intro z hz u hu hzu
      have huk : u.val < probeWidth q + q := by have := k.isLt; simp at hu; omega
      have hzu' : z ⟨u.val, huk⟩ = true := by rwa [← hsnoc z u.val huk]
      unfold probeSystem; simp only [huk, ↓reduceDIte]
      convert hz ⟨u.val, huk⟩ hu hzu' using 1
      funext t; exact hsnoc z t.val (t.isLt.trans huk)
    have hfx' : probeSystem G g k.castSucc (history x' k.castSucc) := by
      unfold probeSystem; simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte]
      convert hfx using 1
      funext t; exact hsnoc x t.val (t.isLt.trans k.isLt)
    have hle' : LocalLE H k.castSucc (history x' k.castSucc) (history y' k.castSucc) := by
      intro u
      have ex : history x' k.castSucc u = history x k u := hsnoc x u.val (u.isLt.trans k.isLt)
      have ey : history y' k.castSucc u = history y k u := hsnoc y u.val (u.isLt.trans k.isLt)
      rw [ex, ey]; exact hle u
    have hres := hRV k.castSucc x' y' (hcb x hx) (hcb y hy) hle' hfx'
    unfold probeSystem at hres; simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte] at hres
    convert hres using 1
    funext t; exact (hsnoc y t.val (t.isLt.trans k.isLt)).symm
  exact probe_forces_core_noLast G hRV' i j

/-! ### 3. Explicit witness graph `H₀` validity and canonical zero output -/

theorem probe_H0_noLast_respects {q : Nat} (G : SignedDAG q) :
    Respects (probeWitnessGraphNoLast G) (probeSystemNoLast G) := by
  intro k p w hle hp
  let h := probeWidth q
  unfold probeSystemNoLast at hp ⊢
  by_cases hkh : k.val < h
  · simp only [show k.val < probeWidth q from hkh, ↓reduceDIte]
  · simp only [show ¬ k.val < probeWidth q from hkh, ↓reduceDIte] at hp ⊢
    have hmode : ∀ t : Fin h, p ⟨t.val, by have := t.isLt; omega⟩ = w ⟨t.val, by have := t.isLt; omega⟩ := fun t => by
      have ht := hle ⟨t.val, by have := t.isLt; omega⟩
      have hpos : (probeWitnessGraphNoLast G).pos k ⟨t.val, by have := t.isLt; omega⟩ := by
        simp only [probeWitnessGraphNoLast, show ¬ k.val < probeWidth q from hkh, show t.val < probeWidth q from t.isLt, ↓reduceDIte]
      have hneg : (probeWitnessGraphNoLast G).neg k ⟨t.val, by have := t.isLt; omega⟩ := by
        simp only [probeWitnessGraphNoLast, show ¬ k.val < probeWidth q from hkh, show t.val < probeWidth q from t.isLt, ↓reduceDIte]
      exact Bool.eq_iff_iff.mpr ⟨ht.1 hpos, ht.2 hneg⟩
    have hmeq : binaryValue (fun t : Fin h => w ⟨t.val, by have := t.isLt; omega⟩) =
        binaryValue (fun t : Fin h => p ⟨t.val, by have := t.isLt; omega⟩) :=
      congrArg binaryValue (funext fun t => (hmode t).symm)
    rw [show (fun t : Fin (probeWidth q) => w ⟨t.val, _⟩) = (fun t : Fin (probeWidth q) => p ⟨t.val, _⟩) from funext fun t => (hmode t).symm]
    constructor <;> intro j hedge hm
    · have hj : h + j.val < k.val := by have := j.isLt; dsimp at this; omega
      have hpos : (probeWitnessGraphNoLast G).pos k ⟨h + j.val, hj⟩ := by
        simp only [probeWitnessGraphNoLast, show ¬ k.val < probeWidth q from hkh,
          show ¬ h + j.val < probeWidth q by dsimp [h]; omega, ↓reduceDIte]
        rwa [show (⟨h + j.val - probeWidth q, by have := j.isLt; dsimp [h] at this ⊢; omega⟩ : Fin _) = j from Fin.ext (by dsimp [h]; omega)]
      exact (hle ⟨h + j.val, hj⟩).1 hpos (hp.1 j hedge hm)
    · have hj : h + j.val < k.val := by have := j.isLt; dsimp at this; omega
      have hneg : (probeWitnessGraphNoLast G).neg k ⟨h + j.val, hj⟩ := by
        simp only [probeWitnessGraphNoLast, show ¬ k.val < probeWidth q from hkh,
          show ¬ h + j.val < probeWidth q by dsimp [h]; omega, ↓reduceDIte]
        rwa [show (⟨h + j.val - probeWidth q, by have := j.isLt; dsimp [h] at this ⊢; omega⟩ : Fin _) = j from Fin.ext (by dsimp [h]; omega)]
      have hp0 : p ⟨h + j.val, hj⟩ = false := hp.2 j hedge hm
      cases hw : w ⟨h + j.val, hj⟩ with
      | false => exact hw
      | true => exact absurd ((hle ⟨h + j.val, hj⟩).2 hneg hw) (by rw [hp0]; decide)

theorem probe_H0_respects {q : Nat} (G : SignedDAG q) (g : Transcript q → Bool) :
    Respects (probeWitnessGraph G) (probeSystem G g) := by
  intro k p w hle hp
  let h := probeWidth q
  unfold probeSystem at hp ⊢
  by_cases hk : k.val < probeWidth q + q
  · simp only [hk, ↓reduceDIte] at hp ⊢
    exact probe_H0_noLast_respects G ⟨k.val, hk⟩ _ _
      (fun u => by
        have hu := hle u
        simp only [probeWitnessGraph, hk, ↓reduceDIte] at hu
        exact hu) hp
  · simp only [hk, ↓reduceDIte] at hp ⊢
    have heq : p = w := funext fun u => by
      have hu := hle u
      simp only [probeWitnessGraph, hk, ↓reduceDIte] at hu
      exact Bool.eq_iff_iff.mpr ⟨hu.1 trivial, hu.2 trivial⟩
    rwa [← heq]

theorem respects_relativeValid {n : Nat} {G : SignedDAG n} {F : System n}
    (h : Respects G F) : RelativeValid G F :=
  fun i x y _ _ => h i (history x i) (history y i)

theorem probe_canonical_zero {q : Nat} (G : SignedDAG q) (g : Transcript q → Bool) :
    (∀ t : Fin (probeWidth q), run (probeSystem G g) ⟨t.val, by omega⟩ = true) ∧
    lastNodeOutput (run (probeSystem G g)) = false := by
  have h1 : ∀ t : Fin (probeWidth q), run (probeSystem G g) ⟨t.val, by omega⟩ = true := fun t => by
    rw [run_spec]
    unfold probeSystem
    simp [show t.val < probeWidth q + q by omega, probeSystemNoLast, t.isLt]
  refine ⟨h1, ?_⟩
  cases hl : lastNodeOutput (run (probeSystem G g)) with
  | false => rfl
  | true =>
    have hf := (run_spec (probeSystem G g) (Fin.last (probeWidth q + q))).mp hl
    unfold probeSystem at hf
    simp only [Fin.val_last, lt_irrefl, ↓reduceDIte] at hf
    have h0 := hf.1 ⟨0, probeWidth_pos q⟩
    have ht := h1 ⟨0, probeWidth_pos q⟩
    exact Bool.noConfusion (ht.symm.trans h0)

/-! ### 4. Rank lower bound, separated exactness, counterexample, and no-last exactness -/

private theorem same_certs_completion {n : Nat} {H : SignedDAG n} {F : System n}
    (hRV : RelativeValid H F) : SameCertificates F (Completion H F) :=
  fun x => agreement_preserves_prefixes (completion_agrees hRV) x n

theorem probe_mu_ge_rank {q : Nat} (G : SignedDAG q) (g : Transcript q → Bool)
    (hg0 : g (zeroTranscript q) = false) {k : Nat} (hk : RankAtLeast G g (topSystem q) k)
    {H : SignedDAG (probeWidth q + q + 1)} (hRV : RelativeValid H (probeSystem G g)) :
    RankAtLeast H lastNodeOutput (Completion H (probeSystem G g)) k := by
  let h := probeWidth q
  obtain ⟨v, hv0, halt, hchain, _⟩ := (rank_certificate G g (topSystem q) (fun _ _ _ _ _ => trivial) k).mp hk
  let w (a : Fin (k + 1)) : Transcript (h + q + 1) := fun u =>
    if hu0 : u.val < h then false
    else if hu : u.val < h + q then v a ⟨u.val - h, by omega⟩
    else g (v a)
  have hcert : ∀ a, Certified (probeSystem G g) (w a) := by
    intro a u _ hwu
    unfold probeSystem
    by_cases hu : u.val < probeWidth q + q
    · simp only [hu, ↓reduceDIte, probeSystemNoLast]
      by_cases huh : u.val < probeWidth q
      · simp only [huh, ↓reduceDIte]
      · simp only [huh, ↓reduceDIte]
        have hm0 : binaryValue (fun t : Fin (probeWidth q) => history (w a) u ⟨t.val, by have := t.isLt; omega⟩) = 0 := by
          have : (fun t : Fin (probeWidth q) => history (w a) u ⟨t.val, by have := t.isLt; omega⟩) = zeroTranscript (probeWidth q) :=
            funext fun t => by simp [history, w, h, t.isLt, zeroTranscript]
          rw [this]; exact binaryValue_zero (probeWidth q)
        constructor <;> intro j _ hm <;> rw [hm0] at hm <;> exact absurd hm.symm (probeMode_pos ..).ne'
    · simp only [hu, ↓reduceDIte]
      have hga : g (v a) = true := by
        simpa [w, h, show ¬ u.val < probeWidth q by omega, hu] using hwu
      refine ⟨fun t => by simp [history, w, h, t.isLt], ?_⟩
      have hgv : (fun i : Fin q => history (w a) u ⟨probeWidth q + i.val, by omega⟩) = v a :=
        funext fun i => by simp [history, w, h, show ¬ probeWidth q + i.val < probeWidth q by omega, show probeWidth q + i.val < probeWidth q + q by omega]
      rw [hgv]; exact hga
  rw [rank_certificate H lastNodeOutput (Completion H (probeSystem G g)) completion_respects k]
  refine ⟨w, funext fun u => ?_, fun j => ?_, fun a b hab u hwa hle => ?_,
    fun a => (same_certs_completion hRV (w a)).mp (hcert a)⟩
  · simp only [w, zeroTranscript, hv0]
    split <;> [rfl; (split <;> [rfl; exact hg0])]
  · simpa only [lastNodeOutput, w, Fin.val_last, show ¬ probeWidth q + q < h by dsimp [h]; omega,
      show ¬ probeWidth q + q < h + q by dsimp [h]; omega, ↓reduceDIte] using halt j
  · by_cases huh : u.val < h
    · simp [w, huh] at hwa
    · by_cases hu : u.val < h + q
      · let i : Fin q := ⟨u.val - h, by omega⟩
        have hvai : v a i = true := by simpa [w, huh, hu] using hwa
        have hleG : LocalLE G i (history (v a) i) (history (v b) i) := by
          intro j
          have hcj : h + j.val < u.val := by have := j.isLt; dsimp [i] at this; omega
          have hf := probe_forces_core G g hRV i j
          have eci : (⟨h + i.val, by omega⟩ : Fin (h + q + 1)) = u := Fin.ext (by dsimp [i]; omega)
          have hu' := hle ⟨h + j.val, hcj⟩
          have ea : history (w a) u ⟨h + j.val, hcj⟩ = history (v a) i j := by simp [history, w, show ¬ h + j.val < h by omega, show h + j.val < h + q by omega]
          have eb : history (w b) u ⟨h + j.val, hcj⟩ = history (v b) i j := by simp [history, w, show ¬ h + j.val < h by omega, show h + j.val < h + q by omega]
          rw [ea, eb] at hu'
          refine ⟨fun hp => hu'.1 (by
              have hc : ∀ (x y : Fin (h + q + 1)) (e : x = y) (u1 : Fin x.val) (u2 : Fin y.val), u1.val = u2.val → H.pos x u1 → H.pos y u2 := by
                intro x y e u1 u2 eu hpx; subst e; rwa [show u2 = u1 from Fin.ext eu.symm]
              exact hc _ u eci _ _ rfl (hf.1 hp)),
            fun hn => hu'.2 (by
              have hc : ∀ (x y : Fin (h + q + 1)) (e : x = y) (u1 : Fin x.val) (u2 : Fin y.val), u1.val = u2.val → H.neg x u1 → H.neg y u2 := by
                intro x y e u1 u2 eu hnx; subst e; rwa [show u2 = u1 from Fin.ext eu.symm]
              exact hc _ u eci _ _ rfl (hf.2 hn))⟩
        simpa [w, huh, hu] using hchain a b hab i hvai hleG
      · have hfa : probeSystem G g u (history (w a) u) := hcert a u u.isLt hwa
        have hca : CertifiedBefore (probeSystem G g) (w a) u.val := fun t ht => hcert a t t.isLt
        have hcb : CertifiedBefore (probeSystem G g) (w b) u.val := fun t ht => hcert b t t.isLt
        have hfb := hRV u (w a) (w b) hca hcb hle hfa
        unfold probeSystem at hfb; simp only [show ¬ u.val < probeWidth q + q from hu, ↓reduceDIte] at hfb
        have hgb : g (v b) = true := by
          have hgv : (fun i : Fin q => history (w b) u ⟨probeWidth q + i.val, by omega⟩) = v b :=
            funext fun i => by simp [history, w, h, show ¬ probeWidth q + i.val < probeWidth q by omega, show probeWidth q + i.val < probeWidth q + q by omega]
          rw [← hgv]; exact hfb.2
        simpa [w, huh, hu] using hgb

theorem probe_mu_ge_global {q : Nat} (G : SignedDAG q) (g : Transcript q → Bool)
    (hg0 : g (zeroTranscript q) = false) {a μ : Nat}
    (ha : IsRank G g (topSystem q) a)
    (hμ : IsOptimalCertifiedRank (probeSystem G g) lastNodeOutput μ) : a ≤ μ := by
  obtain ⟨H, hRV, hrH⟩ := hμ.1
  exact hrH.2 a (probe_mu_ge_rank G g hg0 ha.1 hRV)

private theorem probe_H0_mode_mono {q _n : Nat} {G : SignedDAG q}
    {x y : Transcript (probeWidth q + q + 1)} (hc : Compatible (probeWitnessGraph G) x y)
    (t : Fin (probeWidth q)) (hx : x ⟨t.val, by omega⟩ = true) :
    y ⟨t.val, by omega⟩ = true := by
  apply hc ⟨t.val, by omega⟩ hx
  intro u
  have h1 : t.val < probeWidth q + q := by omega
  have h2 : t.val < probeWidth q := t.isLt
  simp [probeWitnessGraph, probeWitnessGraphNoLast, h1, h2]

private theorem probe_H0_core_compat {q : Nat} {G : SignedDAG q}
    {x y : Transcript (probeWidth q + q + 1)} (hc : Compatible (probeWitnessGraph G) x y)
    (hm : ∀ t : Fin (probeWidth q), x ⟨t.val, by omega⟩ = y ⟨t.val, by omega⟩) :
    Compatible G (probeCoreBits x) (probeCoreBits y) := by
  let h := probeWidth q
  intro i hxi hle
  let ci : Fin (h + q + 1) := ⟨h + i.val, by omega⟩
  apply hc ci hxi
  intro u
  by_cases hu : u.val < h
  · have e := hm ⟨u.val, hu⟩
    exact ⟨fun _ a => by simp only [history]; rwa [← e], fun _ a => by simp only [history]; rwa [e]⟩
  · have hj : u.val - h < i.val := by have := u.isLt; dsimp [ci] at this; omega
    have hi := hle ⟨u.val - h, hj⟩
    have h1 : ci.val < probeWidth q + q := by dsimp [ci, h]; omega
    have h2 : ¬ ci.val < probeWidth q := by dsimp [ci, h]; omega
    have hu' : ¬ u.val < probeWidth q := hu
    have hx : history (probeCoreBits x) i ⟨u.val - h, hj⟩ = history x ci u :=
      congrArg x (Fin.ext (by change probeWidth q + (u.val - h) = u.val; dsimp [h]; omega))
    have hy : history (probeCoreBits y) i ⟨u.val - h, hj⟩ = history y ci u :=
      congrArg y (Fin.ext (by change probeWidth q + (u.val - h) = u.val; dsimp [h]; omega))
    rw [hx, hy] at hi
    refine ⟨fun hp => hi.1 ?_, fun hn => hi.2 ?_⟩
    · simp only [probeWitnessGraph, h1, ↓reduceDIte, probeWitnessGraphNoLast, h2, hu'] at hp
      have hc : ∀ (a b : Fin q) (e : a = b) (u1 : Fin a.val) (u2 : Fin b.val), u1.val = u2.val → G.pos a u1 → G.pos b u2 := by
        intro a b e u1 u2 eu hpx; subst e; rwa [show u2 = u1 from Fin.ext eu.symm]
      exact hc ⟨ci.val - probeWidth q, by dsimp [ci, h]; omega⟩ i (Fin.ext (by dsimp [ci, h]; omega)) _ _ rfl hp
    · simp only [probeWitnessGraph, h1, ↓reduceDIte, probeWitnessGraphNoLast, h2, hu'] at hn
      have hc : ∀ (a b : Fin q) (e : a = b) (u1 : Fin a.val) (u2 : Fin b.val), u1.val = u2.val → G.neg a u1 → G.neg b u2 := by
        intro a b e u1 u2 eu hnx; subst e; rwa [show u2 = u1 from Fin.ext eu.symm]
      exact hc ⟨ci.val - probeWidth q, by dsimp [ci, h]; omega⟩ i (Fin.ext (by dsimp [ci, h]; omega)) _ _ rfl hn

theorem probe_mu_eq_rank_of_separated {q k : Nat} (G : SignedDAG q) (g : Transcript q → Bool)
    (hg0 : g (zeroTranscript q) = false) (hsep : Separated G g k) :
    IsOptimalCertifiedRank (probeSystem G g) lastNodeOutput (2 * k) := by
  let h := probeWidth q
  let H0 := probeWitnessGraph G
  have hRV0 : RelativeValid H0 (probeSystem G g) := respects_relativeValid (probe_H0_respects G g)
  have hge0 := probe_mu_ge_rank G g hg0 hsep.1.1 hRV0
  have hle0 : ∀ l, RankAtLeast H0 lastNodeOutput (Completion H0 (probeSystem G g)) l → l ≤ 2 * k := by
    intro l hl
    by_contra hgt
    have h2k1 := rank_prefix (by omega : 2 * k + 1 ≤ l) completion_respects hl
    obtain ⟨w, hw0, halt, hchain, hcert⟩ :=
      (rank_certificate H0 lastNodeOutput (Completion H0 (probeSystem G g)) completion_respects (2 * k + 1)).mp h2k1
    have hj1 (j : Fin (k + 1)) : 2 * j.val + 1 < 2 * k + 1 + 1 :=
      Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ j.isLt)))
    have hj0 (j : Fin (k + 1)) : 2 * j.val < 2 * k + 1 + 1 :=
      Nat.lt_trans (Nat.lt_succ_self _) (hj1 j)
    have hodd (j : Fin (k + 1)) : lastNodeOutput (w ⟨2 * j.val + 1, hj1 j⟩) = true := by
      have fp := flip_parity halt ⟨2 * j.val + 1, hj1 j⟩
      have h0 : lastNodeOutput (w 0) = false := by rw [hw0]; rfl
      have hm : (2 * j.val + 1) % 2 = 1 := by simp
      dsimp only at fp; rw [h0, hm] at fp; exact fp
    have heven (j : Fin (k + 1)) : lastNodeOutput (w ⟨2 * j.val, hj0 j⟩) = false := by
      have fp := flip_parity halt ⟨2 * j.val, hj0 j⟩
      have h0 : lastNodeOutput (w 0) = false := by rw [hw0]; rfl
      have hm : (2 * j.val) % 2 = 0 := Nat.mul_mod_right 2 j.val
      dsimp only at fp; rw [h0, hm] at fp; exact fp
    have hcert' : ∀ a, Certified (probeSystem G g) (w a) := fun a =>
      (same_certs_completion hRV0 (w a)).mpr (hcert a)
    have hoddInfo (j : Fin (k + 1)) :
        (∀ t : Fin h, w ⟨2 * j.val + 1, hj1 j⟩ ⟨t.val, by omega⟩ = false) ∧
        g (probeCoreBits (w ⟨2 * j.val + 1, hj1 j⟩)) = true := by
      have hf := hcert' ⟨2 * j.val + 1, hj1 j⟩ (Fin.last (probeWidth q + q)) (Fin.last _).isLt (hodd j)
      unfold probeSystem at hf; simp only [Fin.val_last, lt_irrefl, ↓reduceDIte] at hf
      exact ⟨hf.1, hf.2⟩
    let v (j : Fin (k + 1)) : Transcript q := probeCoreBits (w ⟨2 * j.val + 1, hj1 j⟩)
    have hvc : TranscriptChain G v := fun j₁ j₂ hj =>
      probe_H0_core_compat (hchain _ _ (by change 2 * j₁.val + 1 < 2 * j₂.val + 1; omega)) fun t =>
        ((hoddInfo j₁).1 t).trans ((hoddInfo j₂).1 t).symm
    have hvinj' : Function.Injective v := by
      intro j₁ j₂ heq
      have hne : ∀ x y : Fin (k + 1), x < y → v x ≠ v y := fun x y hxy ev => by
        let a : Fin (2 * k + 2) := ⟨2 * x.val + 1, hj1 x⟩
        let b : Fin (2 * k + 2) := ⟨2 * x.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ (Nat.lt_trans hxy y.isLt)) |> fun h => by omega))⟩
        let c : Fin (2 * k + 2) := ⟨2 * y.val + 1, hj1 y⟩
        have hxy' : x.val < y.val := hxy
        have hmb : ∀ t : Fin h, w b ⟨t.val, by omega⟩ = false := fun t => by
          cases hb : w b ⟨t.val, by omega⟩ with
          | false => rfl
          | true =>
            have hbc : b < c := by change 2 * x.val + 2 < 2 * y.val + 1; omega
            exact absurd ((hoddInfo y).1 t) (by rw [probe_H0_mode_mono (q := q) (_n := 0) (hchain b c hbc) t hb]; decide)
        have hcab := probe_H0_core_compat (hchain a b (by change 2 * x.val + 1 < 2 * x.val + 2; omega)) fun t => ((hoddInfo x).1 t).trans (hmb t).symm
        have hcbc := probe_H0_core_compat (hchain b c (by change 2 * x.val + 2 < 2 * y.val + 1; omega)) fun t => (hmb t).trans ((hoddInfo y).1 t).symm
        have hcb_eq : probeCoreBits (w b) = v x := by
          have l1 : binaryValue (v x) ≤ binaryValue (probeCoreBits (w b)) :=
            if e : v x = probeCoreBits (w b) then e ▸ le_rfl else (compatible_binary_lt hcab e).le
          have l2 : binaryValue (probeCoreBits (w b)) ≤ binaryValue (v y) :=
            if e : probeCoreBits (w b) = v y then e ▸ le_rfl else (compatible_binary_lt hcbc e).le
          rw [ev] at l1
          rw [← encode_binaryValue (probeCoreBits (w b)), ← encode_binaryValue (v x), ev,
            show binaryValue (probeCoreBits (w b)) = binaryValue (v y) by omega]
        have hhist : history (w a) (Fin.last (h + q)) = history (w b) (Fin.last (h + q)) := by
          funext u; by_cases hu : u.val < h
          · exact ((hoddInfo x).1 ⟨u.val, hu⟩).trans (hmb ⟨u.val, hu⟩).symm
          · have ec := congrFun hcb_eq ⟨u.val - h, by have := u.isLt; simp at this; omega⟩
            exact (congrArg (w a) (Fin.ext (by simp [h]; omega))).trans
              (ec.symm.trans (congrArg (w b) (Fin.ext (by simp [h]; omega))))
        have hlast := hchain a b (by change 2 * x.val + 1 < 2 * x.val + 2; omega) (Fin.last (h + q)) (hodd x)
          (by rw [hhist]; intro u; exact ⟨fun _ a => a, fun _ a => a⟩)
        exact Bool.noConfusion (hlast.symm.trans (heven ⟨x.val + 1, by omega⟩))
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt'
      · exact (hne j₁ j₂ hlt heq).elim
      · rfl
      · exact (hne j₂ j₁ hgt' heq.symm).elim
    have hle := hsep.2 (k + 1) v hvc (fun j => (hoddInfo j).2) hvinj'
    omega
  exact ⟨⟨H0, hRV0, hge0, hle0⟩, fun H l hRV hrH => hrH.2 (2 * k) (probe_mu_ge_rank G g hg0 hsep.1.1 hRV)⟩

theorem separated_of_gameRankEncoding {n N : Nat} {Q₁ Q₂ A₁ A₂ : Type}
    [Nonempty A₁] [Nonempty A₂] {G : SignedDAG n} {g : Transcript n → Bool}
    {game : TwoProverGame (Fin N) Q₁ Q₂ A₁ A₂}
    (enc : GameRankEncoding G g game) {M : Nat} (hM : game.OptimalCount M) :
    Separated G g M := by
  refine ⟨enc.rank_eq_twice_optimum hM, fun m v hchain hg hinj => ?_⟩
  have hrec : game.CompatibleRecords m :=
    ⟨fun a => enc.readRecord (v a), fun a => enc.recordAccepted _ (hg a),
      fun a b hab => enc.recordsOrdered _ _ (hg a) (hg b) (hchain a b hab) (fun e => hab.ne (hinj e))⟩
  obtain ⟨s, hs⟩ := game.compatible_records_le hrec
  exact hs.trans (hM.2 s)

theorem probe_mu_eq_game_rank (G : SuccinctGame) (M : Nat) (hM : G.OptimalCount M) :
    IsOptimalCertifiedRank
      (probeSystem (compileSigns G.r G.q₁ G.q₂ G.a₁ G.a₂).graph (compileOutput G).eval)
      lastNodeOutput (2 * M) := by
  let _ : Nonempty (Transcript G.a₁) := ⟨zeroTranscript G.a₁⟩
  let _ : Nonempty (Transcript G.a₂) := ⟨zeroTranscript G.a₂⟩
  exact probe_mu_eq_rank_of_separated _ _ (compileOutput_zero G)
    (separated_of_gameRankEncoding (compileGame_encoding G) hM)

/-! ### 5. 3-bit single-node counterexample (`A = 2`, `μ ≥ 4`) -/

theorem probe_single_node_counterexample :
    counterexampleOutput (zeroTranscript 3) = false ∧
    counterexampleOutput (fun _ => true) = false ∧
    IsRank counterexampleGraph counterexampleOutput (topSystem 3) 2 ∧
    ∀ μ, IsOptimalCertifiedRank (probeSystem counterexampleGraph counterexampleOutput) lastNodeOutput μ → 4 ≤ μ := by
  have h0 : counterexampleOutput (zeroTranscript 3) = false := by decide
  have h1 : counterexampleOutput (fun _ => true) = false := by decide
  refine ⟨h0, h1, ?_, ?_⟩
  · have htop : Respects counterexampleGraph (topSystem 3) := fun _ _ _ _ _ => trivial
    constructor
    · rw [rank_certificate _ _ _ htop 2]
      let v : Fin 3 → Transcript 3 := fun
        | ⟨0, _⟩ => zeroTranscript 3
        | ⟨1, _⟩ => fun i => decide (i.val = 2)
        | ⟨_ + 2, _⟩ => fun _ => true
      refine ⟨v, rfl, fun j => by fin_cases j <;> decide,
        fun a b hab i hai _ => by fin_cases a <;> fin_cases b <;> fin_cases i <;> simp_all [v, zeroTranscript],
        fun _ _ _ _ => trivial⟩
    · intro l hl
      by_contra hgt
      have h3 := rank_prefix (by omega : 3 ≤ l) htop hl
      obtain ⟨v, hv0, halt, hchain, _⟩ := (rank_certificate _ _ _ htop 3).mp h3
      have hmono : ∀ (a b : Fin 4), a < b → ∀ i, v a i = true → v b i = true := fun a b hab i hi =>
        hchain a b hab i hi fun _ => ⟨False.elim, False.elim⟩
      have gv1 : counterexampleOutput (v 1) = true := by
        have := flip_parity halt 1; simpa [hv0, h0] using this
      have gv2 : counterexampleOutput (v 2) = false := by
        have := flip_parity halt 2; simpa [hv0, h0] using this
      have gv3 : counterexampleOutput (v 3) = true := by
        have := flip_parity halt 3; simpa [hv0, h0] using this
      have hall : ∀ i, v 2 i = true := by
        have hv1_ne : v 1 ≠ zeroTranscript 3 := fun e => by rw [e, h0] at gv1; cases gv1
        have hw1 : 1 ≤ hammingWeight (v 1) := by
          unfold counterexampleOutput at gv1; simp at gv1; omega
        have hwt : ∀ u : Transcript 3,
            hammingWeight u = (if u 0 then 1 else 0) + (if u 1 then 1 else 0) + (if u 2 then 1 else 0) := by
          have htbl : ∀ a b c : Bool,
              hammingWeight (fun i : Fin 3 => if i.val = 0 then a else if i.val = 1 then b else c) =
                (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by decide
          intro u
          have hu : u = fun i : Fin 3 => if i.val = 0 then u 0 else if i.val = 1 then u 1 else u 2 :=
            funext fun i => by fin_cases i <;> rfl
          conv_lhs => rw [hu]
          exact htbl (u 0) (u 1) (u 2)
        have hw2 : hammingWeight (v 2) = 0 ∨ hammingWeight (v 2) = 3 := by
          unfold counterexampleOutput at gv2; simp at gv2
          have hle : hammingWeight (v 2) ≤ 3 := by
            rw [hwt]; cases v 2 0 <;> cases v 2 1 <;> cases v 2 2 <;> decide
          omega
        have hw12 : hammingWeight (v 1) ≤ hammingWeight (v 2) := by
          rw [hwt, hwt]
          have m0 := hmono 1 2 (by decide) 0
          have m1 := hmono 1 2 (by decide) 1
          have m2 := hmono 1 2 (by decide) 2
          cases h10 : v 1 0 <;> cases h11 : v 1 1 <;> cases h12 : v 1 2 <;>
            cases h20 : v 2 0 <;> cases h21 : v 2 1 <;> cases h22 : v 2 2 <;> simp_all
        have hw23 : hammingWeight (v 2) = 3 := by omega
        rw [hwt] at hw23
        cases h20 : v 2 0 <;> cases h21 : v 2 1 <;> cases h22 : v 2 2 <;>
          simp only [h20, h21, h22, ↓reduceIte, Bool.false_eq_true] at hw23 <;> try omega
        intro i; fin_cases i <;> first | exact h20 | exact h21 | exact h22
      have hv3_eq : v 3 = fun _ => true := funext fun i => hmono 2 3 (by decide) i (hall i)
      rw [hv3_eq, h1] at gv3; cases gv3
  · intro μ hμ
    obtain ⟨H, hRV, hrH⟩ := hμ.1
    let h := probeWidth 3
    let F := probeSystem counterexampleGraph counterexampleOutput
    let mk (c : Transcript 3) (t : Bool) : Transcript (h + 3 + 1) := fun u =>
      if u.val < h then false
      else if hu : u.val < h + 3 then c ⟨u.val - h, by omega⟩
      else t
    have hcert (c : Transcript 3) (t : Bool) (ht : t = true → counterexampleOutput c = true) :
        Certified F (mk c t) := by
      intro u _ hwu
      unfold F probeSystem
      by_cases hu : u.val < probeWidth 3 + 3
      · simp only [hu, ↓reduceDIte, probeSystemNoLast]
        by_cases huh : u.val < probeWidth 3
        · simp only [huh, ↓reduceDIte]
        · simp only [huh, ↓reduceDIte]
          exact ⟨fun _ hp => hp.elim, fun _ hn => hn.elim⟩
      · simp only [hu, ↓reduceDIte]
        have htt : t = true := by simpa [mk, h, show ¬ u.val < probeWidth 3 by omega, hu] using hwu
        refine ⟨fun i => by simp [history, mk, h, i.isLt], ?_⟩
        have hmc : (fun i : Fin 3 => history (mk c t) u ⟨probeWidth 3 + i.val, by omega⟩) = c :=
          funext fun i => by simp [history, mk, h, show ¬ probeWidth 3 + i.val < probeWidth 3 by omega, show probeWidth 3 + i.val < probeWidth 3 + 3 by omega]
        rw [hmc]; exact ht htt
    have hneg1 : H.neg (Fin.last (h + 3)) ⟨h + 1, by simp⟩ := by
      let c101 : Transcript 3 := fun i => decide (i.val ≠ 1)
      let c111 : Transcript 3 := fun _ => true
      by_contra hnn
      have hle : LocalLE H (Fin.last (h + 3)) (history (mk c101 false) (Fin.last (h + 3)))
          (history (mk c111 false) (Fin.last (h + 3))) := by
        intro u
        by_cases hu : u.val = h + 1
        · have e : u = ⟨h + 1, by simp⟩ := Fin.ext hu
          rw [e]
          refine ⟨fun _ hf => by simp [history, mk, c101, show ¬ h + 1 < h by omega] at hf,
            fun hn => (hnn hn).elim⟩
        · have eq : history (mk c101 false) (Fin.last (h + 3)) u =
              history (mk c111 false) (Fin.last (h + 3)) u := by
            unfold history mk c101 c111
            by_cases hlt : u.val < h
            · simp [hlt]
            · simp [hlt, show u.val < h + 3 by have := u.isLt; simp at this; omega, show u.val - h ≠ 1 by omega]
          rw [eq]; exact ⟨fun _ a => a, fun _ a => a⟩
      have hf1 : F (Fin.last (probeWidth 3 + 3)) (history (mk c101 false) (Fin.last (probeWidth 3 + 3))) := by
        unfold F probeSystem; simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
        refine ⟨fun i => by simp [history, mk, h, i.isLt], ?_⟩
        have : (fun i : Fin 3 => history (mk c101 false) (Fin.last (probeWidth 3 + 3)) ⟨probeWidth 3 + i.val, by simp⟩) = c101 :=
          funext fun i => by simp [history, mk, h, show ¬ probeWidth 3 + i.val < probeWidth 3 by omega, show probeWidth 3 + i.val < probeWidth 3 + 3 by omega]
        rw [this]; decide
      have hf2 := hRV (Fin.last (probeWidth 3 + 3)) (mk c101 false) (mk c111 false)
        (fun t ht => hcert c101 false (fun h => by cases h) t t.isLt)
        (fun t ht => hcert c111 false (fun h => by cases h) t t.isLt) hle hf1
      unfold F probeSystem at hf2; simp only [Fin.val_last, lt_irrefl, ↓reduceDIte] at hf2
      have : (fun i : Fin 3 => history (mk c111 false) (Fin.last (probeWidth 3 + 3)) ⟨probeWidth 3 + i.val, by simp⟩) = c111 :=
        funext fun i => by simp [history, mk, h, show ¬ probeWidth 3 + i.val < probeWidth 3 by omega, show probeWidth 3 + i.val < probeWidth 3 + 3 by omega]
      rw [this] at hf2; exact Bool.noConfusion (hf2.2.symm.trans h1)
    let c000 : Transcript 3 := fun _ => false
    let c001 : Transcript 3 := fun i => decide (i.val = 2)
    let c011 : Transcript 3 := fun i => decide (1 ≤ i.val)
    let c111 : Transcript 3 := fun _ => true
    let seq : Fin 5 → Transcript (h + 3 + 1) := fun
      | ⟨0, _⟩ => mk c000 false
      | ⟨1, _⟩ => mk c001 true
      | ⟨2, _⟩ => mk c011 false
      | ⟨3, _⟩ => mk c011 true
      | ⟨_ + 4, _⟩ => mk c111 false
    have hsc : ∀ a, Certified F (seq a) := fun a => by
      fin_cases a <;> apply hcert <;> decide
    have hcomp : TranscriptChain H seq := fun a b hab u hu hle => by
      by_cases hlast : u = Fin.last (h + 3)
      · subst hlast
        have drop (c1 c2 : Transcript 3) (hc1 : counterexampleOutput c1 = true) (hc2 : counterexampleOutput c2 = false) :
            ¬ LocalLE H (Fin.last (h + 3)) (history (mk c1 true) (Fin.last (h + 3)))
              (history (mk c2 false) (Fin.last (h + 3))) := fun hl => by
          have hf1 := hcert c1 true (fun _ => hc1) (Fin.last (h + 3)) (Fin.last _).isLt
            (by simp [mk, show ¬ h + 3 < h by omega])
          have hf2 := hRV (Fin.last (h + 3)) (mk c1 true) (mk c2 false)
            (fun t _ => hcert c1 true (fun _ => hc1) t t.isLt)
            (fun t _ => hcert c2 false (fun e => by cases e) t t.isLt) hl hf1
          unfold F probeSystem at hf2; simp only [Fin.val_last] at hf2
          have e : (fun i : Fin 3 => history (mk c2 false) (Fin.last (probeWidth 3 + 3)) ⟨probeWidth 3 + i.val, by simp⟩) = c2 :=
            funext fun i => by simp [history, mk, h, show ¬ probeWidth 3 + i.val < probeWidth 3 by omega, show probeWidth 3 + i.val < probeWidth 3 + 3 by omega]
          have h2 : counterexampleOutput (fun i : Fin 3 => history (mk c2 false) (Fin.last (probeWidth 3 + 3)) ⟨probeWidth 3 + i.val, by simp⟩) = true := hf2.2
          rw [e, hc2] at h2; cases h2
        have d12 : ¬ LocalLE H (Fin.last (h + 3)) (history (mk c001 true) (Fin.last (h + 3)))
            (history (mk c011 false) (Fin.last (h + 3))) := fun hl => by
          have := (hl ⟨h + 1, by simp⟩).2 hneg1 (by simp [history, mk, c011, show ¬ h + 1 < h by omega])
          simp [history, mk, c001, show ¬ h + 1 < h by omega] at this
        have hlt : a.val < b.val := hab
        fin_cases a <;> fin_cases b <;> dsimp [seq] at hlt hu hle ⊢
        all_goals first
          | omega
          | exact (d12 hle).elim
          | exact (drop _ _ (by decide) (by decide) hle).elim
          | (simp [mk, show ¬ h + 3 < h by omega] at hu ⊢)
      · have hu3 : u.val < h + 3 := by have := u.isLt; simp [Fin.ext_iff] at hlast; omega
        have hlt : a.val < b.val := hab
        fin_cases a <;> fin_cases b <;> dsimp [seq] at hlt hu ⊢
        all_goals first
          | omega
          | (by_cases huh : u.val < h
             · simp [mk, huh] at hu
             · simp only [mk, huh, ↓reduceIte, hu3, ↓reduceDIte] at hu ⊢
               have : u.val - h = 0 ∨ u.val - h = 1 ∨ u.val - h = 2 := by omega
               rcases this with e | e | e <;> simp [c000, c001, c011, c111, e] at hu ⊢)
    apply hrH.2 4
    rw [rank_certificate H lastNodeOutput (Completion H F) completion_respects 4]
    exact ⟨seq, funext fun u => by simp only [seq, mk, c000, zeroTranscript]; split <;> [rfl; (split <;> rfl)],
      fun j => by fin_cases j <;> simp [lastNodeOutput, seq, mk,
        show ¬ probeWidth 3 + 3 < h by dsimp [h]; omega,
        show ¬ probeWidth 3 + 3 < h + 3 by dsimp [h]; omega],
      hcomp, fun a => (same_certs_completion hRV (seq a)).mp (hsc a)⟩

/-! ### 6. Non-single-node wrapper preserves `μ = A` for all `g(0) = g(1) = 0` -/

theorem probe_no_last_mu_eq_rank {q a : Nat} (G : SignedDAG q) (g : Transcript q → Bool)
    (hg0 : g (zeroTranscript q) = false) (hg1 : g (fun _ => true) = false)
    (ha : IsRank G g (topSystem q) a) :
    IsOptimalCertifiedRank (probeSystemNoLast G) (probeOuterOutput g) a := by
  let h := probeWidth q
  have houter0 (v : Transcript (h + q)) :
      probeOuterOutput g v = true ↔ (∀ t : Fin h, v ⟨t.val, by omega⟩ = false) ∧ g (probeCoreBitsNoLast v) = true := by
    simp only [probeOuterOutput, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_imp_iff, Bool.not_eq_true']
    rfl
  have houterEq0 (v : Transcript (h + q)) (hm : ∀ t : Fin h, v ⟨t.val, by omega⟩ = false) :
      probeOuterOutput g v = g (probeCoreBitsNoLast v) := by
    apply Bool.eq_iff_iff.mpr; rw [houter0]; exact and_iff_right hm
  have hge : ∀ (H : SignedDAG (h + q)), RelativeValid H (probeSystemNoLast G) →
      RankAtLeast H (probeOuterOutput g) (Completion H (probeSystemNoLast G)) a := by
    intro H hRV
    obtain ⟨v, hv0, halt, hchain, _⟩ := (rank_certificate G g (topSystem q) (fun _ _ _ _ _ => trivial) a).mp ha.1
    let w (idx : Fin (a + 1)) : Transcript (h + q) := fun u =>
      if hu0 : u.val < h then false else v idx ⟨u.val - h, by omega⟩
    have hw_mode (idx : Fin (a + 1)) (t : Fin h) : w idx ⟨t.val, by omega⟩ = false := by simp [w, t.isLt]
    have hw_core (idx : Fin (a + 1)) : probeCoreBitsNoLast (w idx) = v idx :=
      funext fun i => by simp [probeCoreBitsNoLast, w, h]
    rw [rank_certificate H (probeOuterOutput g) (Completion H (probeSystemNoLast G)) completion_respects a]
    refine ⟨w, funext fun u => by simp [w, hv0, zeroTranscript],
      fun j => by rw [houterEq0 _ (hw_mode _), houterEq0 _ (hw_mode _), hw_core, hw_core]; exact halt j,
      fun x y hxy u hxu hle => ?_,
      fun idx => (same_certs_completion hRV (w idx)).mp fun u _ _ => ?_⟩
    · by_cases huh : u.val < h
      · simp [w, huh] at hxu
      · let i : Fin q := ⟨u.val - h, by omega⟩
        have hxi : v x i = true := by simpa [w, huh] using hxu
        have hleG : LocalLE G i (history (v x) i) (history (v y) i) := fun j => by
          have hcj : h + j.val < u.val := by have := j.isLt; dsimp [i] at this; omega
          have hf := probe_forces_core_noLast G hRV i j
          have eci : (⟨h + i.val, by omega⟩ : Fin (h + q)) = u := Fin.ext (by dsimp [i]; omega)
          have hu' := hle ⟨h + j.val, hcj⟩
          have ex : history (w x) u ⟨h + j.val, hcj⟩ = history (v x) i j := by simp [history, w, show ¬ h + j.val < h by omega]
          have ey : history (w y) u ⟨h + j.val, hcj⟩ = history (v y) i j := by simp [history, w, show ¬ h + j.val < h by omega]
          rw [ex, ey] at hu'
          exact ⟨fun hp => hu'.1 (by
              have hc : ∀ (x y : Fin (h + q)) (e : x = y) (u1 : Fin x.val) (u2 : Fin y.val), u1.val = u2.val → H.pos x u1 → H.pos y u2 := by
                intro x y e u1 u2 eu hpx; subst e; rwa [show u2 = u1 from Fin.ext eu.symm]
              exact hc _ u eci _ _ rfl (hf.1 hp)),
            fun hn => hu'.2 (by
              have hc : ∀ (x y : Fin (h + q)) (e : x = y) (u1 : Fin x.val) (u2 : Fin y.val), u1.val = u2.val → H.neg x u1 → H.neg y u2 := by
                intro x y e u1 u2 eu hnx; subst e; rwa [show u2 = u1 from Fin.ext eu.symm]
              exact hc _ u eci _ _ rfl (hf.2 hn))⟩
        simpa [w, huh] using hchain x y hxy i hxi hleG
    · unfold probeSystemNoLast
      by_cases huh : u.val < probeWidth q
      · simp only [huh, ↓reduceDIte]
      · simp only [huh, ↓reduceDIte]
        have hm0 : binaryValue (fun t : Fin (probeWidth q) => history (w idx) u ⟨t.val, by have := t.isLt; omega⟩) = 0 := by
          have : (fun t : Fin (probeWidth q) => history (w idx) u ⟨t.val, by have := t.isLt; omega⟩) = zeroTranscript (probeWidth q) :=
            funext fun t => by simp [history, w, h, t.isLt, zeroTranscript]
          rw [this]; exact binaryValue_zero (probeWidth q)
        exact ⟨fun _ _ hm => absurd (hm0 ▸ hm).symm (probeMode_pos ..).ne',
          fun _ _ hm => absurd (hm0 ▸ hm).symm (probeMode_pos ..).ne'⟩
  let H0 := probeWitnessGraphNoLast G
  have hRV0 : RelativeValid H0 (probeSystemNoLast G) := respects_relativeValid (probe_H0_noLast_respects G)
  have hle : ∀ l, RankAtLeast H0 (probeOuterOutput g) (Completion H0 (probeSystemNoLast G)) l → l ≤ a := by
    intro l hl
    cases l with
    | zero => exact Nat.zero_le _
    | succ l =>
      obtain ⟨w, hw0, halt, hchain, _⟩ :=
        (rank_certificate H0 (probeOuterOutput g) (Completion H0 (probeSystemNoLast G)) completion_respects (l + 1)).mp hl
      have hz : probeOuterOutput g (w 0) = false := by
        rw [hw0, houterEq0 _ (fun _ => rfl)]
        exact hg0
      have hmodeMono : ∀ (x y : Fin (l + 2)), x < y → ∀ t : Fin h,
          w x ⟨t.val, by omega⟩ = true → w y ⟨t.val, by omega⟩ = true := fun x y hxy t hxt =>
        hchain x y hxy ⟨t.val, by omega⟩ hxt fun _ => by simp [H0, probeWitnessGraphNoLast, h, t.isLt]
      have hcoreC : ∀ (x y : Fin (l + 2)), x < y →
          (∀ t : Fin h, w x ⟨t.val, by omega⟩ = w y ⟨t.val, by omega⟩) →
          Compatible G (probeCoreBitsNoLast (w x)) (probeCoreBitsNoLast (w y)) := by
        intro x y hxy hm i hxi hli
        apply hchain x y hxy ⟨h + i.val, by omega⟩ hxi
        intro u
        by_cases hu : u.val < h
        · have e := hm ⟨u.val, hu⟩
          exact ⟨fun _ b => by rw [history]; dsimp only; rwa [← e], fun _ b => by rw [history]; dsimp only; rwa [e]⟩
        · have hj : u.val - h < i.val := by have := u.isLt; dsimp at this; omega
          have hi := hli ⟨u.val - h, hj⟩
          have ex : history (probeCoreBitsNoLast (w x)) i ⟨u.val - h, hj⟩ = history (w x) ⟨h + i.val, by omega⟩ u :=
            congrArg (w x) (Fin.ext (by simp [h]; omega))
          have ey : history (probeCoreBitsNoLast (w y)) i ⟨u.val - h, hj⟩ = history (w y) ⟨h + i.val, by omega⟩ u :=
            congrArg (w y) (Fin.ext (by simp [h]; omega))
          rw [ex, ey] at hi
          refine ⟨fun hp => hi.1 ?_, fun hn => hi.2 ?_⟩
          · simp only [H0, probeWitnessGraphNoLast, show ¬ h + i.val < probeWidth q by dsimp [h]; omega,
              show ¬ u.val < probeWidth q from hu, ↓reduceDIte] at hp
            have hc : ∀ (a b : Fin q) (e : a = b) (u1 : Fin a.val) (u2 : Fin b.val), u1.val = u2.val → G.pos a u1 → G.pos b u2 := by
              intro a b e u1 u2 eu hpx; subst e; rwa [show u2 = u1 from Fin.ext eu.symm]
            exact hc ⟨h + i.val - probeWidth q, by dsimp [h]; omega⟩ i (Fin.ext (by dsimp [h]; omega)) _ _ rfl hp
          · simp only [H0, probeWitnessGraphNoLast, show ¬ h + i.val < probeWidth q by dsimp [h]; omega,
              show ¬ u.val < probeWidth q from hu, ↓reduceDIte] at hn
            have hc : ∀ (a b : Fin q) (e : a = b) (u1 : Fin a.val) (u2 : Fin b.val), u1.val = u2.val → G.neg a u1 → G.neg b u2 := by
              intro a b e u1 u2 eu hnx; subst e; rwa [show u2 = u1 from Fin.ext eu.symm]
            exact hc ⟨h + i.val - probeWidth q, by dsimp [h]; omega⟩ i (Fin.ext (by dsimp [h]; omega)) _ _ rfl hn
      apply ha.2 (l + 1)
      rw [rank_certificate G g (topSystem q) (fun _ _ _ _ _ => trivial) (l + 1)]
      by_cases hpar : (l + 1) % 2 = 1
      · have hlast : probeOuterOutput g (w (Fin.last (l + 1))) = true := by
          have := flip_parity halt (Fin.last (l + 1)); simpa [hz, hpar] using this
        have hmAll : ∀ (x : Fin (l + 2)) (t : Fin h), w x ⟨t.val, by omega⟩ = false := fun x t => by
          by_cases hx : x = Fin.last (l + 1)
          · exact hx ▸ ((houter0 _).mp hlast).1 t
          · cases hxt : w x ⟨t.val, by omega⟩ with
            | false => rfl
            | true =>
              have hxlt : x < Fin.last (l + 1) := by have := x.isLt; simp [Fin.ext_iff] at hx; exact show x.val < l + 1 by omega
              exact absurd (((houter0 _).mp hlast).1 t) (by rw [hmodeMono x (Fin.last (l + 1)) hxlt t hxt]; decide)
        exact ⟨fun x => probeCoreBitsNoLast (w x), funext fun i => by simp [probeCoreBitsNoLast, hw0, zeroTranscript],
          fun j => by rw [← houterEq0 _ (hmAll _), ← houterEq0 _ (hmAll _)]; exact halt j,
          fun x y hxy => hcoreC x y hxy fun t => (hmAll x t).trans (hmAll y t).symm,
          fun _ _ _ _ => trivial⟩
      · have hprev : probeOuterOutput g (w ⟨l, by omega⟩) = true := by
          have := flip_parity halt ⟨l, by omega⟩; simpa [hz, show l % 2 = 1 by omega] using this
        have hlastF : probeOuterOutput g (w (Fin.last (l + 1))) = false := by
          have := flip_parity halt (Fin.last (l + 1)); simpa [hz, show (l + 1) % 2 = 0 by omega] using this
        have hmInit : ∀ (x : Fin (l + 2)), x.val ≤ l → ∀ t : Fin h, w x ⟨t.val, by omega⟩ = false := fun x hx t => by
          by_cases he : x = ⟨l, by omega⟩
          · exact he ▸ ((houter0 _).mp hprev).1 t
          · cases hxt : w x ⟨t.val, by omega⟩ with
            | false => rfl
            | true => exact absurd (((houter0 _).mp hprev).1 t) (by simp [hmodeMono x ⟨l, by omega⟩ (by simp [Fin.ext_iff] at he; change x.val < l; omega) t hxt])
        let u (x : Fin (l + 2)) : Transcript q :=
          if x.val ≤ l then probeCoreBitsNoLast (w x) else fun _ => true
        have hgu : ∀ x : Fin (l + 2), g (u x) = probeOuterOutput g (w x) := fun x => by
          by_cases hx : x.val ≤ l
          · simp [u, hx, houterEq0 _ (hmInit x hx)]
          · have ex : x = Fin.last (l + 1) := Fin.ext (by have := x.isLt; simp; omega)
            simp [u, ex, hg1, hlastF]
        refine ⟨u, funext fun i => by simp [u, probeCoreBitsNoLast, hw0, zeroTranscript],
          fun j => by rw [hgu, hgu]; exact halt j, fun x y hxy => ?_, fun _ _ _ _ => trivial⟩
        have hx : x.val ≤ l := by have := y.isLt; change x.val < y.val at hxy; omega
        by_cases hy : y.val ≤ l
        · simp only [u, hx, hy, ↓reduceIte]
          exact hcoreC x y hxy fun t => (hmInit x hx t).trans (hmInit y hy t).symm
        · intro i _ _; simp [u, hy]
  exact ⟨⟨H0, hRV0, hge H0 hRV0, hle⟩, fun H l hRV hrH => hrH.2 a (hge H hRV)⟩

end NPOracle.GameComplexity
