import Theoretical.Quantum.QuantumCompileGates

open scoped BigOperators

namespace NPOracle.QuantumQuery.GateCircuit

open OracleDiagonal.QuantumOracleCircuit (Layout)

/-- `ActsAs gs P f` means: whenever `ψ` is supported on computational-basis states satisfying `P`,
`eval gs ψ` is supported on `P` and equals `b ↦ ψ (f b)` on `P`. -/
def ActsAs {n : Nat} (gs : List (Call elementaryLib n)) (P : Bits n → Prop) (f : Bits n → Bits n) : Prop :=
  ∀ (ψ : State n), (∀ b, ¬ P b → ψ b = 0) →
    ∀ b, eval gs ψ b = if @decide (P b) (Classical.propDecidable _) then ψ (f b) else 0

theorem actsAs_nil {n : Nat} (P : Bits n → Prop) : ActsAs ([] : List (Call elementaryLib n)) P id := by
  intro ψ hψ b; by_cases h : P b <;> simp [h, hψ]

theorem actsAs_append {n : Nat} {gs₁ gs₂ : List (Call elementaryLib n)} {P : Bits n → Prop}
    {f₁ f₂ : Bits n → Bits n} (h₁ : ActsAs gs₁ P f₁) (h₂ : ActsAs gs₂ P f₂)
    (hpres : ∀ b, P b → P (f₂ b)) :
    ActsAs (gs₁ ++ gs₂) P (f₁ ∘ f₂) := by
  intro ψ hψ b
  rw [eval_append, h₂ (eval gs₁ ψ) (fun c hc => by rw [h₁ ψ hψ c]; simp [hc])]
  by_cases hb : P b
  · simp only [hb, decide_true, ite_true, Function.comp_apply]
    rw [h₁ ψ hψ (f₂ b)]
    simp [hpres b hb]
  · simp [hb]

theorem actsAs_congr {n : Nat} {gs : List (Call elementaryLib n)} {P : Bits n → Prop}
    {f₁ f₂ : Bits n → Bits n} (h : ActsAs gs P f₁) (heq : ∀ b, P b → f₁ b = f₂ b) :
    ActsAs gs P f₂ := by
  intro ψ hψ b
  rw [h ψ hψ b]
  by_cases hb : P b <;> simp [hb, heq]

theorem actsAs_weaken {n : Nat} {gs : List (Call elementaryLib n)} {P Q : Bits n → Prop}
    {f : Bits n → Bits n} (h : ActsAs gs Q f) (hPQ : ∀ b, P b → Q b)
    (hf : ∀ b, Q b → P (f b) → P b) : ActsAs gs P f := by
  intro ψ hψ b
  rw [h ψ (fun c hc => hψ c (fun hp => hc (hPQ c hp)))]
  by_cases hp : P b
  · simp [hp, hPQ b hp]
  · by_cases hq : Q b
    · simp only [hp, decide_false, Bool.false_eq_true, ite_false, hq, decide_true, ite_true]
      exact hψ (f b) (fun hpf => hp (hf b hq hpf))
    · simp [hp, hq]

/-- All ancilla wires in `anc` are `false`. -/
def CleanAnc {n : Nat} (anc : List (Fin n)) (b : Bits n) : Prop :=
  ∀ a ∈ anc, b a = false

theorem actsAs_mkX {n : Nat} (t : Fin n) (P : Bits n → Prop) (hpres : ∀ b, P (flipBit t b) → P b) :
    ActsAs [mkX t] P (flipBit t) := by
  intro ψ hψ b
  simp only [eval_cons, eval_nil, Call.eval_mkX]
  by_cases hb : P b
  · simp [hb]
  · simp only [hb, decide_false, Bool.false_eq_true, ite_false]
    exact hψ _ (fun hp => hb (hpres b hp))

theorem actsAs_mkCNOT {n : Nat} (c t : Fin n) (hct : c ≠ t) (P : Bits n → Prop)
    (hpres : ∀ b, P (cnotFlip c t b) → P b) :
    ActsAs [mkCNOT c t hct] P (cnotFlip c t) := by
  intro ψ hψ b
  simp only [eval_cons, eval_nil, Call.eval_mkCNOT]
  by_cases hb : P b
  · simp [hb]
  · simp only [hb, decide_false, Bool.false_eq_true, ite_false]
    exact hψ _ (fun hp => hb (hpres b hp))

theorem actsAs_mkCCNOT {n : Nat} (c₁ c₂ t : Fin n) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t)
    (P : Bits n → Prop) (hpres : ∀ b, P (ccnotFlip c₁ c₂ t b) → P b) :
    ActsAs [mkCCNOT c₁ c₂ t h12 h1t h2t] P (ccnotFlip c₁ c₂ t) := by
  intro ψ hψ b
  simp only [eval_cons, eval_nil, Call.eval_mkCCNOT]
  by_cases hb : P b
  · simp [hb]
  · simp only [hb, decide_false, Bool.false_eq_true, ite_false]
    exact hψ _ (fun hp => hb (hpres b hp))

/-- Conditionally flip `t` iff predicate `cond b` holds. -/
def condFlip {n : Nat} (cond : Bits n → Bool) (t : Fin n) (b : Bits n) : Bits n :=
  if cond b then flipBit t b else b

private theorem cleanAnc_update_iff {n : Nat} {anc : List (Fin n)} {t : Fin n}
    (ht : t ∉ anc) (b : Bits n) : CleanAnc anc (flipBit t b) ↔ CleanAnc anc b := by
  constructor <;> intro h a ha
  · have hne : a ≠ t := fun he => ht (he ▸ ha)
    simpa [flipBit, hne] using h a ha
  · have hne : a ≠ t := fun he => ht (he ▸ ha)
    simpa [flipBit, hne] using h a ha

private theorem cleanAnc_condFlip_iff {n : Nat} {anc : List (Fin n)} {t : Fin n}
    (ht : t ∉ anc) (cond : Bits n → Bool) (b : Bits n) :
    CleanAnc anc (condFlip cond t b) ↔ CleanAnc anc b := by
  dsimp [condFlip]; split
  · exact cleanAnc_update_iff ht b
  · exact Iff.rfl

theorem mcx_spec {n : Nat} : ∀ (ctrls : List (Fin n)) (t : Fin n) (anc : List (Fin n)),
    ctrls.Nodup → t ∉ ctrls → anc.Nodup → t ∉ anc → (∀ c ∈ ctrls, c ∉ anc) →
    ctrls.length ≤ anc.length + 2 →
    ActsAs (mcx ctrls t anc) (CleanAnc anc) (condFlip (fun b => ctrls.all b) t) ∧
    (mcx ctrls t anc).length ≤ 2 * ctrls.length + 1 ∧
    UsesOnlyClassical (mcx ctrls t anc)
  | [], t, anc, _, _, _, hta, _, _ => by
    refine ⟨?_, by simp [mcx], fun c hc => by simp [mcx] at hc; subst hc; exact .inl rfl⟩
    simp only [mcx]
    exact actsAs_congr (actsAs_mkX t _ (fun b => (cleanAnc_update_iff hta b).mp))
      (fun _ _ => by simp [condFlip])
  | [c], t, anc, _, htc, _, hta, _, _ => by
    have hne : c ≠ t := fun h => htc (by simp [h])
    refine ⟨?_, by simp [mcx, hne], fun g hg => by simp [mcx, hne] at hg; subst hg; exact .inr (.inl rfl)⟩
    simp only [mcx, dite_eq_left hne]
    exact actsAs_congr (actsAs_mkCNOT c t hne _ (fun b => (cleanAnc_condFlip_iff hta (fun b => b c) b).mp))
      (fun _ _ => by simp [cnotFlip, condFlip])
  | [c₁, c₂], t, anc, hnd, htc, _, hta, _, _ => by
    have h12 : c₁ ≠ c₂ := by simpa using hnd
    have h1t : c₁ ≠ t := fun h => htc (by simp [h])
    have h2t : c₂ ≠ t := fun h => htc (by simp [h])
    refine ⟨?_, by simp [mcx, h12, h1t, h2t], fun g hg => by
      simp [mcx, h12, h1t, h2t] at hg; subst hg; exact .inr (.inr rfl)⟩
    simp only [mcx, dite_eq_left (show c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t from ⟨h12, h1t, h2t⟩)]
    exact actsAs_congr (actsAs_mkCCNOT c₁ c₂ t h12 h1t h2t _
        (fun b => (cleanAnc_condFlip_iff hta (fun b => b c₁ && b c₂) b).mp))
      (fun _ _ => by simp [ccnotFlip, condFlip])
  | _ :: _ :: _ :: _, _, [], _, _, _, _, _, hlen => by simp at hlen
  | c₁ :: c₂ :: c₃ :: rest, t, a :: anc, hnd, htc, hand, hta, hdisj, hlen => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd hand
    simp only [List.mem_cons, not_or] at htc hta
    have h12 : c₁ ≠ c₂ := hnd.1.1
    have h1a : c₁ ≠ a := fun h => hdisj c₁ (by simp) (by simp [h])
    have h2a : c₂ ≠ a := fun h => hdisj c₂ (by simp) (by simp [h])
    have ha3 : a ≠ c₃ := fun h => hdisj c₃ (by simp) (by simp [h])
    have harest : ∀ x ∈ rest, a ≠ x := fun x hx h => hdisj x (by simp [hx]) (by simp [h])
    have hnd' : (a :: c₃ :: rest).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨ha3, fun h => hdisj a (by simp [h]) (by simp)⟩, hnd.2.2⟩
    have htc' : t ∉ a :: c₃ :: rest := by simp [hta.1, htc.2.2.1, htc.2.2.2]
    have hdisj' : ∀ c ∈ a :: c₃ :: rest, c ∉ anc := by
      intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
      · exact hand.1
      · exact fun ha => hdisj c (by simp [hc']) (List.mem_cons_of_mem _ ha)
    obtain ⟨hmid, hmidLen, hmidCls⟩ :=
      mcx_spec (a :: c₃ :: rest) t anc hnd' htc' hand.2 hta.2 hdisj' (by simp at hlen ⊢; omega)
    let step := mkCCNOT c₁ c₂ a h12 h1a h2a
    have hstep : ActsAs [step] (CleanAnc anc) (ccnotFlip c₁ c₂ a) :=
      actsAs_mkCCNOT c₁ c₂ a h12 h1a h2a _ (fun b hb =>
        (cleanAnc_condFlip_iff hand.1 (fun b => b c₁ && b c₂) b).mp hb)
    have hpresStep : ∀ b, CleanAnc anc b → CleanAnc anc (ccnotFlip c₁ c₂ a b) :=
      fun b hb => (cleanAnc_condFlip_iff hand.1 (fun b => b c₁ && b c₂) b).mpr hb
    have hpresMid : ∀ b, CleanAnc anc b → CleanAnc anc (condFlip (fun b => (a :: c₃ :: rest).all b) t b) :=
      fun b => (cleanAnc_condFlip_iff hta.2 _ b).mpr
    have hcomp := actsAs_append (actsAs_append hstep hmid hpresMid) hstep hpresStep
    let F := (ccnotFlip c₁ c₂ a ∘ condFlip (fun b => (a :: c₃ :: rest).all b) t) ∘ ccnotFlip c₁ c₂ a
    have hF_eval : ∀ (b : Bits n), b a = false →
        F b = condFlip (fun b => (c₁ :: c₂ :: c₃ :: rest).all b) t b := by
      intro b hba
      have hmid_all : ∀ s : Bool, (c₃ :: rest).all (Function.update b a s) = (c₃ :: rest).all b := by
        intro s; simp only [List.all_cons, Function.update_of_ne ha3.symm]
        congr 1; apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
        exact forall_congr' fun x => imp_congr_right fun hx => by rw [Function.update_of_ne (harest x hx).symm]
      dsimp only [F, Function.comp_apply, ccnotFlip, condFlip]
      by_cases h12b : b c₁ = true ∧ b c₂ = true
      · have h12t : (b c₁ && b c₂) = true := by simp [h12b]
        rw [ite_eq_left h12t]
        have hba' : (flipBit a b) a = true := by simp [flipBit, hba]
        have hrest_eq : (a :: c₃ :: rest).all (flipBit a b) = (c₃ :: rest).all b := by
          simp only [List.all_cons, hba', Bool.true_and]
          exact hmid_all (!b a)
        have hall_eq : (c₁ :: c₂ :: c₃ :: rest).all b = (c₃ :: rest).all b := by
          simp [List.all_cons, h12b]
        simp only [hrest_eq, hall_eq]
        cases hr : (c₃ :: rest).all b
        · simp only [Bool.false_eq_true, ite_false]
          have h12t' : (flipBit a b c₁ && flipBit a b c₂) = true := by
            simp [flipBit, h1a, h2a, h12b]
          rw [ite_eq_left h12t', flipBit_self]
        · simp only [ite_true]
          have h12t' : (flipBit t (flipBit a b) c₁ && flipBit t (flipBit a b) c₂) = true := by
            simp [flipBit, Ne.symm htc.1, Ne.symm htc.2.1, h1a, h2a, h12b]
          rw [ite_eq_left h12t']
          funext i
          by_cases hit : i = t
          · subst hit; simp [flipBit, hta.1]
          · by_cases hia : i = a
            · subst hia; simp [flipBit, Ne.symm hta.1]
            · simp [flipBit, hit, hia]
      · have h12f : (b c₁ && b c₂) = false := by cases hc1 : b c₁ <;> cases hc2 : b c₂ <;> simp_all
        have hall_f : (c₁ :: c₂ :: c₃ :: rest).all b = false := by
          simp [List.all_cons, ← Bool.and_assoc, h12f]
        have hmid_f : (a :: c₃ :: rest).all b = false := by simp [List.all_cons, hba]
        simp [h12f, hall_f, hmid_f]
    have hF_a : ∀ b : Bits n, F b a = b a := by
      intro b
      dsimp only [F, Function.comp_apply, ccnotFlip, condFlip]
      have h12_inv : ∀ (u : Bits n) (w : Fin n), w ≠ c₁ → w ≠ c₂ →
          (flipBit w u c₁ && flipBit w u c₂) = (u c₁ && u c₂) := fun u w h1 h2 => by
        simp [flipBit, h1.symm, h2.symm]
      have ha_t : ∀ u : Bits n, flipBit t u a = u a := fun u => Function.update_of_ne (Ne.symm hta.1) _ _
      by_cases h12b : (b c₁ && b c₂) = true
      · simp only [h12b, ite_true]
        by_cases hm : (a :: c₃ :: rest).all (flipBit a b) = true
        · simp only [hm, ite_true]
          rw [h12_inv _ t htc.1 htc.2.1, h12_inv _ a h1a.symm h2a.symm]
          simp [h12b, flipBit, Ne.symm hta.1]
        · simp only [hm, Bool.false_eq_true, ite_false]
          rw [h12_inv _ a h1a.symm h2a.symm]
          simp [h12b, flipBit]
      · simp only [h12b, Bool.false_eq_true, ite_false]
        by_cases hm : (a :: c₃ :: rest).all b = true
        · simp only [hm, ite_true]
          rw [h12_inv _ t htc.1 htc.2.1]
          simp [h12b, ha_t]
        · simp only [hm, Bool.false_eq_true, ite_false, h12b]
    simp only [mcx, dite_eq_left (show c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a from ⟨h12, h1a, h2a⟩)]
    refine ⟨actsAs_congr (actsAs_weaken hcomp (fun b hb x hx => hb x (List.mem_cons_of_mem _ hx)) ?_)
        (fun b hb => hF_eval b (hb a (by simp))),
      by simp at hmidLen ⊢; omega, ?_⟩
    · intro b hbq hpf x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · rw [← hF_a b]; exact hpf x (by simp)
      · exact hbq x hx'
    · intro g hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with (rfl | h) | rfl
      · exact .inr (.inr rfl)
      · exact hmidCls g h
      · exact .inr (.inr rfl)
  termination_by ctrls _ _ => ctrls.length

private def flipMask {n : Nat} (pat : List (Fin n × Bool)) (b : Bits n) : Bits n :=
  pat.foldr (fun p acc => if p.2 then acc else flipBit p.1 acc) b

private theorem flipMask_apply {n : Nat} : ∀ (pat : List (Fin n × Bool)),
    (pat.map Prod.fst).Nodup → ∀ (b : Bits n) (i : Fin n),
      flipMask pat b i = if pat.any (fun p => decide (p.1 = i) && !p.2) then !b i else b i
  | [], _, _, _ => by simp [flipMask]
  | (c, v) :: rest, hnd, b, i => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have ih := flipMask_apply rest hnd.2 b i
    cases v
    · have hstep : flipMask ((c, false) :: rest) b i = flipBit c (flipMask rest b) i := rfl
      rw [hstep, List.any_cons]
      by_cases h : i = c
      · subst h
        have hnone : rest.any (fun p => decide (p.1 = i) && !p.2) = false := by
          apply List.any_eq_false.mpr; intro p hp
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
          intro he _; exact hnd.1 ⟨p, hp, he⟩
        simp [flipBit, ih, hnone]
      · simp [flipBit, h, Ne.symm h, ih]
    · have hstep : flipMask ((c, true) :: rest) b i = flipMask rest b i := rfl
      rw [hstep, List.any_cons, ih]; simp

private theorem flipMask_involutive {n : Nat} (pat : List (Fin n × Bool))
    (hnd : (pat.map Prod.fst).Nodup) (b : Bits n) : flipMask pat (flipMask pat b) = b := by
  funext i; rw [flipMask_apply pat hnd, flipMask_apply pat hnd]; split <;> simp

private theorem toggleFalse_spec {n : Nat} : ∀ (pat : List (Fin n × Bool)) (anc : List (Fin n)),
    (pat.map Prod.fst).Nodup → (∀ c ∈ pat.map Prod.fst, c ∉ anc) →
    ActsAs (toggleFalse pat) (CleanAnc anc) (flipMask pat) ∧
    (toggleFalse pat).length ≤ pat.length ∧
    UsesOnlyClassical (toggleFalse pat)
  | [], _, _, _ => ⟨actsAs_nil _, by simp [toggleFalse], fun _ h => by simp [toggleFalse] at h⟩
  | (c, v) :: rest, anc, hnd, hdisj => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hca : c ∉ anc := hdisj c (by simp)
    obtain ⟨hr, hl, hc⟩ := toggleFalse_spec rest anc hnd.2 (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))
    cases v
    · simp only [toggleFalse, List.filterMap_cons, Bool.false_eq_true, ite_false]
      have hx := actsAs_mkX c (CleanAnc anc) (fun b => (cleanAnc_update_iff hca b).mp)
      have hpres : ∀ b, CleanAnc anc b → CleanAnc anc (flipMask rest b) := by
        intro b hb a ha; rw [flipMask_apply rest hnd.2 b a]
        have hnone : rest.any (fun p => decide (p.1 = a) && !p.2) = false := by
          apply List.any_eq_false.mpr; intro p hp
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
          intro he _; exact hdisj a (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, he⟩)) ha
        simp [hnone, hb a ha]
      have hact := actsAs_append hx hr hpres
      have hfn : flipBit c ∘ flipMask rest = flipMask ((c, false) :: rest) := rfl
      rw [hfn] at hact
      refine ⟨hact, by simp [toggleFalse] at hl ⊢; omega, fun g hg => ?_⟩
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact .inl rfl
      · exact hc g hg'
    · simp only [toggleFalse, List.filterMap_cons, ite_true]
      exact ⟨hr, by simp [toggleFalse] at hl ⊢; omega, hc⟩

theorem patternX_spec {n : Nat} (pat : List (Fin n × Bool)) (t : Fin n) (anc : List (Fin n))
    (hnd : (pat.map Prod.fst).Nodup) (htp : t ∉ pat.map Prod.fst) (hand : anc.Nodup)
    (hta : t ∉ anc) (hdisj : ∀ c ∈ pat.map Prod.fst, c ∉ anc) (hlen : pat.length ≤ anc.length + 2) :
    ActsAs (patternX pat t anc) (CleanAnc anc)
      (condFlip (fun b => pat.all (fun p => b p.1 == p.2)) t) ∧
    (patternX pat t anc).length ≤ 4 * pat.length + 1 ∧
    UsesOnlyClassical (patternX pat t anc) := by
  obtain ⟨htog, htogLen, htogCls⟩ := toggleFalse_spec pat anc hnd hdisj
  obtain ⟨hmcx, hmcxLen, hmcxCls⟩ :=
    mcx_spec (pat.map Prod.fst) t anc hnd htp hand hta hdisj (by simpa using hlen)
  have hpresTog : ∀ b, CleanAnc anc b → CleanAnc anc (flipMask pat b) := by
    intro b hb a ha; rw [flipMask_apply pat hnd b a]
    have hnone : pat.any (fun p => decide (p.1 = a) && !p.2) = false := by
      apply List.any_eq_false.mpr; intro p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro he _; exact hdisj a (List.mem_map.mpr ⟨p, hp, he⟩) ha
    simp [hnone, hb a ha]
  have hpresMcx : ∀ b, CleanAnc anc b →
      CleanAnc anc (condFlip (fun b => (pat.map Prod.fst).all b) t b) :=
    fun b => (cleanAnc_condFlip_iff hta _ b).mpr
  have hall : ∀ b, (pat.map Prod.fst).all (flipMask pat b) = pat.all (fun p => b p.1 == p.2) := by
    intro b; rw [List.all_map]; apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
    refine forall_congr' fun p => imp_congr_right fun hp => ?_
    simp only [Function.comp_apply, flipMask_apply pat hnd b p.1]
    have hiff : pat.any (fun q => decide (q.1 = p.1) && !q.2) = !p.2 := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨q, hq, heq, hnq⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
        have hij : i = j := by
          have hinj := List.nodup_iff_injective_getElem.mp hnd
          have h := @hinj ⟨i, by simp [hi]⟩ ⟨j, by simp [hj]⟩ (by simpa using heq)
          exact congrArg Fin.val h
        subst hij; exact hnq
      · intro hnp; exact ⟨p, hp, rfl, hnp⟩
    rw [hiff]; cases p.2 <;> cases b p.1 <;> rfl
  have hflip_comm : ∀ b, flipMask pat (flipBit t b) = flipBit t (flipMask pat b) := by
    intro b; funext i; rw [flipMask_apply pat hnd]
    by_cases hi : i = t
    · subst hi
      have hnone : pat.any (fun p => decide (p.1 = i) && !p.2) = false := by
        apply List.any_eq_false.mpr; intro p hp
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro he _; exact htp (List.mem_map.mpr ⟨p, hp, he⟩)
      simp [flipBit, hnone, flipMask_apply pat hnd]
    · simp [flipBit, hi, flipMask_apply pat hnd]
  refine ⟨actsAs_congr (actsAs_append (actsAs_append htog hmcx hpresMcx) htog hpresTog) (fun b _ => ?_),
    by simp only [patternX, List.length_append, List.length_map] at hmcxLen ⊢; omega, ?_⟩
  · dsimp only [Function.comp_apply, condFlip]; simp only [hall b]
    by_cases hm : (pat.all fun p => b p.1 == p.2) = true
    · simp [hm, hflip_comm, flipMask_involutive pat hnd b]
    · simp [hm, flipMask_involutive pat hnd b]
  · intro g hg; simp only [patternX, List.mem_append] at hg
    rcases hg with (h | h) | h
    · exact htogCls g h
    · exact hmcxCls g h
    · exact htogCls g h

private theorem flatMap_length_le {α β : Type} (xs : List α) (f : α → List β) (B : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ B) : (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h x List.mem_cons_self
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem truthTableGates_spec {n k : Nat} (inp : Fin k → Fin n) (t : Fin n) (anc : List (Fin n))
    (f : Bits k → Bool) (hinj : Function.Injective inp) (ht : ∀ i, inp i ≠ t)
    (hand : anc.Nodup) (hta : t ∉ anc) (hdisj : ∀ i, inp i ∉ anc) (hlen : k ≤ anc.length + 2) :
    ActsAs (truthTableGates inp t anc f) (CleanAnc anc) (condFlip (fun b => f (b ∘ inp)) t) ∧
    (truthTableGates inp t anc f).length ≤ 2 ^ k * (4 * k + 1) ∧
    UsesOnlyClassical (truthTableGates inp t anc f) := by
  let pat (x : Bits k) := List.ofFn fun i : Fin k => (inp i, x i)
  have hmap (x : Bits k) : (pat x).map Prod.fst = List.ofFn inp := by rw [List.map_ofFn]; rfl
  have hnd (x : Bits k) : ((pat x).map Prod.fst).Nodup := by rw [hmap, List.nodup_ofFn]; exact hinj
  have htp (x : Bits k) : t ∉ (pat x).map Prod.fst := by
    rw [hmap, List.mem_ofFn]; rintro ⟨i, hi⟩; exact ht i hi
  have hd (x : Bits k) : ∀ c ∈ (pat x).map Prod.fst, c ∉ anc := by
    intro c hc; rw [hmap, List.mem_ofFn] at hc; rcases hc with ⟨i, rfl⟩; exact hdisj i
  have hstep_all : ∀ (xs : List (Fin (2 ^ k))), xs.Nodup →
      ActsAs (xs.flatMap fun idx =>
        let x := binaryTranscript k idx.val; if f x then patternX (pat x) t anc else [])
        (CleanAnc anc)
        (condFlip (fun b => xs.any fun idx =>
          f (binaryTranscript k idx.val) && decide (b ∘ inp = binaryTranscript k idx.val)) t) := by
    intro xs hxs
    induction xs with
    | nil => exact actsAs_congr (actsAs_nil _) (fun _ _ => by simp [condFlip])
    | cons idx rest ih =>
      simp only [List.nodup_cons] at hxs
      have ihr := ih hxs.2
      simp only [List.flatMap_cons]
      let x := binaryTranscript k idx.val
      have hpresRest := fun b => (cleanAnc_condFlip_iff hta (fun b => rest.any fun j =>
        f (binaryTranscript k j.val) && decide (b ∘ inp = binaryTranscript k j.val)) b).mpr
      by_cases hfx : f x = true
      · simp only [x, hfx, ite_true] at ihr ⊢
        obtain ⟨hp, _, _⟩ := patternX_spec (pat x) t anc (hnd x) (htp x) hand hta (hd x) (by simpa [pat] using hlen)
        apply actsAs_congr (actsAs_append hp ihr hpresRest); intro b _
        have hmatch : ∀ c : Bits n, (pat x).all (fun p => c p.1 == p.2) = decide (c ∘ inp = x) := by
          intro c; apply Bool.eq_iff_iff.mpr
          simp only [pat, List.ofFn_eq_map, List.all_map, List.all_eq_true, List.mem_finRange,
            Function.comp_apply, beq_iff_eq, decide_eq_true_eq, funext_iff, forall_const]
        have htinp : ∀ c : Bits n, flipBit t c ∘ inp = c ∘ inp := fun c =>
          funext fun i => Function.update_of_ne (ht i) _ _
        dsimp only [Function.comp_apply, condFlip]
        by_cases hrest : (rest.any fun j =>
            f (binaryTranscript k j.val) && decide (b ∘ inp = binaryTranscript k j.val)) = true
        · simp only [List.any_cons, hrest, ite_true, hmatch, htinp, Bool.or_true]
          have hne : b ∘ inp ≠ x := by
            intro he
            obtain ⟨j, hjr, hje⟩ := List.any_eq_true.mp hrest
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hje
            have hv := congrArg binaryValue (he.symm.trans hje.2)
            rw [binaryValue_encode, binaryValue_encode, Nat.mod_eq_of_lt idx.isLt,
              Nat.mod_eq_of_lt j.isLt] at hv
            exact hxs.1 (Fin.ext hv ▸ hjr)
          simp [hne]
        · rw [Bool.not_eq_true] at hrest
          simp only [hmatch]
          simp only [x] at hfx ⊢
          simp only [List.any_cons, hfx, Bool.true_and, hrest, Bool.false_eq_true, ite_false, Bool.or_false]
      · simp only [x] at hfx ⊢
        rw [Bool.not_eq_true] at hfx
        simp only [hfx, Bool.false_eq_true, ite_false, List.nil_append]
        exact actsAs_congr ihr (fun b _ => by
          have hb : ((idx :: rest).any fun j => f (binaryTranscript k j.val) &&
              decide (b ∘ inp = binaryTranscript k j.val)) =
            (rest.any fun j => f (binaryTranscript k j.val) &&
              decide (b ∘ inp = binaryTranscript k j.val)) := by simp [List.any_cons, hfx]
          simp only [condFlip, hb])
  refine ⟨actsAs_congr (hstep_all (List.finRange (2 ^ k)) (List.nodup_finRange _)) (fun b _ => ?_), ?_, ?_⟩
  · have hbool : ((List.finRange (2 ^ k)).any fun idx =>
        f (binaryTranscript k idx.val) && decide (b ∘ inp = binaryTranscript k idx.val)) = f (b ∘ inp) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨idx, hf, he⟩; rwa [he]
      · intro hf
        refine ⟨⟨binaryValue (b ∘ inp), binary_bound _⟩, ?_⟩
        have he := encode_binaryValue (b ∘ inp)
        exact ⟨he.symm ▸ hf, he.symm⟩
    simp only [condFlip, hbool]
  · simpa [truthTableGates, pat] using flatMap_length_le (List.finRange (2 ^ k))
      (fun idx => let x := binaryTranscript k idx.val; if f x then patternX (pat x) t anc else [])
      (4 * k + 1) (fun idx _ => by
        dsimp only; split
        · simpa [pat] using (patternX_spec (pat _) t anc (hnd _) (htp _) hand hta (hd _) (by simpa [pat] using hlen)).2.1
        · simp)
  · intro g hg
    simp only [truthTableGates, List.mem_flatMap, List.mem_finRange, true_and] at hg
    rcases hg with ⟨idx, hg'⟩
    split at hg'
    · exact (patternX_spec (pat _) t anc (hnd _) (htp _) hand hta (hd _) (by simpa [pat] using hlen)).2.2 g hg'
    · simp at hg'

/-- Fold of pointwise conditional flips for an `m`-bit lookup or parallel batch. -/
def condFlipList {n : Nat} {α : Type} (xs : List α) (cond : α → Bits n → Bool)
    (tgt : α → Fin n) (b : Bits n) : Bits n :=
  xs.foldr (fun x acc => condFlip (cond x) (tgt x) acc) b

theorem condFlipList_spec {n : Nat} {α : Type} (xs : List α) (hnd : xs.Nodup)
    (cond : α → Bits n → Bool) (tgt : α → Fin n)
    (htgt : Function.Injective tgt)
    (hindep : ∀ x y (b : Bits n), cond x (flipBit (tgt y) b) = cond x b)
    (b : Bits n) (w : Fin n) :
    condFlipList xs cond tgt b w =
      if h : ∃ x ∈ xs, tgt x = w then Bool.xor (b w) (cond h.choose b) else b w := by
  have hindep_list : ∀ (ys : List α) (x : α), cond x (condFlipList ys cond tgt b) = cond x b := by
    intro ys x; induction ys with
    | nil => rfl
    | cons y rest ih =>
      change cond x (condFlip (cond y) (tgt y) (condFlipList rest cond tgt b)) = cond x b
      dsimp only [condFlip]; split
      · rw [hindep, ih]
      · exact ih
  induction xs with
  | nil => simp [condFlipList]
  | cons x rest ih =>
    simp only [List.nodup_cons] at hnd
    have ihr := ih hnd.2
    simp only [condFlipList, List.foldr_cons]
    change condFlip (cond x) (tgt x) (condFlipList rest cond tgt b) w = _
    dsimp only [condFlip]; simp only [hindep_list rest x]
    by_cases hw : w = tgt x
    · subst hw
      have hnot : ¬ ∃ y ∈ rest, tgt y = tgt x := by rintro ⟨y, hy, he⟩; exact hnd.1 (htgt he ▸ hy)
      have ha : condFlipList rest cond tgt b (tgt x) = b (tgt x) := by rw [ihr, dite_eq_right hnot]
      have hex : ∃ y ∈ x :: rest, tgt y = tgt x := ⟨x, by simp, rfl⟩
      rw [dite_eq_left hex, htgt hex.choose_spec.2]
      cases cond x b <;> simp [flipBit, ha]
    · have hno : (if cond x b = true then flipBit (tgt x) (condFlipList rest cond tgt b)
          else condFlipList rest cond tgt b) w = condFlipList rest cond tgt b w := by
        split <;> simp [flipBit, hw]
      rw [hno, ihr]
      by_cases h1 : ∃ y ∈ rest, tgt y = w
      · have h2 : ∃ y ∈ x :: rest, tgt y = w := ⟨h1.choose, List.mem_cons_of_mem _ h1.choose_spec.1, h1.choose_spec.2⟩
        rw [dite_eq_left h1, dite_eq_left h2]
        congr 2; exact htgt (h1.choose_spec.2.trans h2.choose_spec.2.symm)
      · have h2 : ¬ ∃ y ∈ x :: rest, tgt y = w := by
          rintro ⟨y, hy, he⟩; rcases List.mem_cons.mp hy with rfl | hy'
          · exact hw he.symm
          · exact h1 ⟨y, hy', he⟩
        rw [dite_eq_right h1, dite_eq_right h2]

private theorem condFlipList_preserves {n : Nat} {α : Type} {P : Bits n → Prop}
    (ys : List α) (cond : α → Bits n → Bool) (tgt : α → Fin n)
    (hpres : ∀ y ∈ ys, ∀ b, P b → P (condFlip (cond y) (tgt y) b))
    (b : Bits n) (hb : P b) : P (condFlipList ys cond tgt b) := by
  induction ys with
  | nil => exact hb
  | cons y rest ih =>
    exact hpres y List.mem_cons_self _
      (ih (fun z hz => hpres z (List.mem_cons_of_mem _ hz)))

theorem actsAs_flatMap_condFlip {n : Nat} {α : Type} {P : Bits n → Prop}
    (xs : List α) (g : α → List (Call elementaryLib n))
    (cond : α → Bits n → Bool) (tgt : α → Fin n)
    (hg : ∀ x ∈ xs, ActsAs (g x) P (condFlip (cond x) (tgt x)))
    (hpres : ∀ x ∈ xs, ∀ b, P b → P (condFlip (cond x) (tgt x) b)) :
    ActsAs (xs.flatMap g) P (condFlipList xs cond tgt) := by
  induction xs with
  | nil => exact actsAs_nil P
  | cons x rest ih =>
    simp only [List.flatMap_cons]
    have ihr := ih (fun y hy => hg y (List.mem_cons_of_mem _ hy))
      (fun y hy => hpres y (List.mem_cons_of_mem _ hy))
    exact actsAs_append (hg x List.mem_cons_self) ihr
      (condFlipList_preserves rest cond tgt fun y hy => hpres y (List.mem_cons_of_mem _ hy))

theorem lookupGates_spec {n k m : Nat} (inp : Fin k → Fin n) (out : Fin m → Fin n) (anc : List (Fin n))
    (f : Bits k → Bits m) (hinj : Function.Injective inp) (hout : Function.Injective out)
    (hio : ∀ i j, inp i ≠ out j) (hand : anc.Nodup) (hoa : ∀ j, out j ∉ anc)
    (hia : ∀ i, inp i ∉ anc) (hlen : k ≤ anc.length + 2) :
    ActsAs (lookupGates inp out anc f) (CleanAnc anc)
      (fun b w => if h : ∃ j : Fin m, out j = w then Bool.xor (b w) (f (b ∘ inp) h.choose) else b w) ∧
    (lookupGates inp out anc f).length ≤ m * (2 ^ k * (4 * k + 1)) ∧
    UsesOnlyClassical (lookupGates inp out anc f) := by
  have hact := actsAs_flatMap_condFlip (List.finRange m)
    (fun j => truthTableGates inp (out j) anc (fun x => f x j))
    (fun j b => f (b ∘ inp) j) out
    (fun j _ => (truthTableGates_spec inp (out j) anc _ hinj (fun i => hio i j) hand (hoa j) hia hlen).1)
    (fun j _ b => (cleanAnc_condFlip_iff (hoa j) _ b).mpr)
  refine ⟨actsAs_congr hact (fun b _ => funext fun w => ?_), ?_, ?_⟩
  · rw [condFlipList_spec _ (List.nodup_finRange _) _ _ hout
      (fun _ j c => by congr 1; funext i; exact Function.update_of_ne (hio i j) _ _)]
    by_cases h1 : ∃ j ∈ List.finRange m, out j = w
    · have h2 : ∃ j : Fin m, out j = w := ⟨h1.choose, h1.choose_spec.2⟩
      rw [dite_eq_left h1, dite_eq_left h2]
      congr 2; exact hout (h1.choose_spec.2.trans h2.choose_spec.symm)
    · have h2 : ¬ ∃ j : Fin m, out j = w := by rintro ⟨j, hj⟩; exact h1 ⟨j, List.mem_finRange j, hj⟩
      rw [dite_eq_right h1, dite_eq_right h2]
  · simpa [lookupGates] using flatMap_length_le (List.finRange m)
      (fun j => truthTableGates inp (out j) anc (fun x => f x j)) (2 ^ k * (4 * k + 1))
      (fun j _ => (truthTableGates_spec inp (out j) anc _ hinj (fun i => hio i j) hand (hoa j) hia hlen).2.1)
  · intro g hg
    simp only [lookupGates, List.mem_flatMap, List.mem_finRange, true_and] at hg
    rcases hg with ⟨j, hg'⟩
    exact (truthTableGates_spec inp (out j) anc _ hinj (fun i => hio i j) hand (hoa j) hia hlen).2.2 g hg'

private theorem batch_lane_disj {wires n : Nat} (hw : wires ≤ n) (l : Layout wires)
    (anc : List (Fin n)) (hanc : ∀ a ∈ anc, wires ≤ a.val) (lane : Fin l.width) :
    let lift (i : Fin wires) : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hw⟩
    let inp : Fin l.addressBits → Fin n := fun j =>
      lift (l.order ⟨(finProdFinEquiv (lane, j)).val,
        lt_of_lt_of_le (finProdFinEquiv (lane, j)).isLt (Nat.le_trans (Nat.le_add_right _ _) l.fits)⟩)
    let tgt : Fin n :=
      lift (l.order ⟨l.width * l.addressBits + lane.val,
        lt_of_lt_of_le (Nat.add_lt_add_left lane.isLt _) l.fits⟩)
    Function.Injective inp ∧ (∀ j, inp j ≠ tgt) ∧ tgt ∉ anc ∧ (∀ j, inp j ∉ anc) := by
  refine ⟨fun i j hij => ?_, fun j h => ?_, fun h => ?_, fun j h => ?_⟩
  · have hv := congrArg Fin.val hij
    have ho : l.order ⟨(finProdFinEquiv (lane, i)).val,
        lt_of_lt_of_le (finProdFinEquiv (lane, i)).isLt (Nat.le_trans (Nat.le_add_right _ _) l.fits)⟩ =
      l.order ⟨(finProdFinEquiv (lane, j)).val,
        lt_of_lt_of_le (finProdFinEquiv (lane, j)).isLt (Nat.le_trans (Nat.le_add_right _ _) l.fits)⟩ :=
      Fin.ext hv
    have h2 := congrArg Fin.val (l.order.injective ho)
    exact (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext h2))).2
  · have hv := congrArg Fin.val h
    have ho : l.order ⟨(finProdFinEquiv (lane, j)).val,
        lt_of_lt_of_le (finProdFinEquiv (lane, j)).isLt (Nat.le_trans (Nat.le_add_right _ _) l.fits)⟩ =
      l.order ⟨l.width * l.addressBits + lane.val,
        lt_of_lt_of_le (Nat.add_lt_add_left lane.isLt _) l.fits⟩ := Fin.ext hv
    have h2 : (finProdFinEquiv (lane, j)).val = l.width * l.addressBits + lane.val :=
      congrArg Fin.val (l.order.injective ho)
    have := (finProdFinEquiv (lane, j)).isLt; omega
  · have h1 := hanc _ h
    have h2 := (l.order ⟨l.width * l.addressBits + lane.val,
      lt_of_lt_of_le (Nat.add_lt_add_left lane.isLt _) l.fits⟩).isLt
    dsimp at h1; omega
  · have h1 := hanc _ h
    have h2 := (l.order ⟨(finProdFinEquiv (lane, j)).val,
      lt_of_lt_of_le (finProdFinEquiv (lane, j)).isLt (Nat.le_trans (Nat.le_add_right _ _) l.fits)⟩).isLt
    dsimp at h1; omega

theorem layout_basis_addr {wires : Nat} (l : Layout wires) (c : Bits wires)
    (lane : Fin l.width) (j : Fin l.addressBits) :
    (l.basis c).1 lane j = c (l.order ⟨(finProdFinEquiv (lane, j)).val,
      lt_of_lt_of_le (finProdFinEquiv (lane, j)).isLt (Nat.le_trans (Nat.le_add_right _ _) l.fits)⟩) := rfl

theorem layout_basis_tgt {wires : Nat} (l : Layout wires) (c : Bits wires) (lane : Fin l.width) :
    (l.basis c).2.1 lane = c (l.order ⟨l.width * l.addressBits + lane.val,
      lt_of_lt_of_le (Nat.add_lt_add_left lane.isLt _) l.fits⟩) := rfl

theorem layout_basis_work {wires : Nat} (l : Layout wires) (c : Bits wires)
    (s : Fin (wires - (l.width * l.addressBits + l.width))) :
    (l.basis c).2.2 s = c (l.order ⟨l.width * l.addressBits + l.width + s.val, by omega⟩) := rfl

theorem batchOracleGates_spec {wires n : Nat} (hw : wires ≤ n) (l : Layout wires)
    (anc : List (Fin n)) (f : Bits l.addressBits → Bool)
    (hand : anc.Nodup) (hanc : ∀ a ∈ anc, wires ≤ a.val) (hlen : l.addressBits ≤ anc.length + 2)
    (ψ : State wires) :
    eval (batchOracleGates hw l anc f) (padState hw ψ) =
      padState hw (basisRelabel l.basis.symm
        (basisPermutation (batchPermutation f) (basisRelabel l.basis ψ))) := by
  let lift (i : Fin wires) : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hw⟩
  let inpOf (lane : Fin l.width) : Fin l.addressBits → Fin n := fun j =>
    lift (l.order ⟨(finProdFinEquiv (lane, j)).val,
      lt_of_lt_of_le (finProdFinEquiv (lane, j)).isLt (Nat.le_trans (Nat.le_add_right _ _) l.fits)⟩)
  let tgtOf (lane : Fin l.width) : Fin n :=
    lift (l.order ⟨l.width * l.addressBits + lane.val,
      lt_of_lt_of_le (Nat.add_lt_add_left lane.isLt _) l.fits⟩)
  have htgt_ge : ∀ (lane : Fin l.width) (i : Fin n), wires ≤ i.val → i ≠ tgtOf lane := by
    intro lane i hi he; rw [he] at hi; exact absurd hi (Nat.not_le_of_gt (l.order _).isLt)
  have hact := actsAs_flatMap_condFlip (P := CleanAbove (m := wires)) (List.finRange l.width)
    (fun lane => truthTableGates (inpOf lane) (tgtOf lane) anc f)
    (fun lane b => f (b ∘ inpOf lane)) tgtOf
    (fun lane _ => by
      obtain ⟨h1, h2, h3, h4⟩ := batch_lane_disj hw l anc hanc lane
      refine actsAs_weaken (truthTableGates_spec _ _ anc f h1 h2 hand h3 h4 hlen).1
        (fun b hb a ha => hb a (hanc a ha)) (fun b _ hpf i hi => ?_)
      have hne := htgt_ge lane i hi
      have := hpf i hi; dsimp [condFlip] at this; split at this <;> simpa [flipBit, hne] using this)
    (fun lane _ b hb i hi => by
      have hne := htgt_ge lane i hi
      dsimp [condFlip]; split <;> simpa [flipBit, hne] using hb i hi)
  have htgt_inj : Function.Injective tgtOf := fun i j hij => by
    have hv : (l.order ⟨l.width * l.addressBits + i.val,
        lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) l.fits⟩).val =
      (l.order ⟨l.width * l.addressBits + j.val,
        lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) l.fits⟩).val := congrArg (Fin.val (n := n)) hij
    have h2 : l.width * l.addressBits + i.val = l.width * l.addressBits + j.val :=
      congrArg Fin.val (l.order.injective (Fin.ext hv))
    exact Fin.ext (by omega)
  have hindep : ∀ (l₁ l₂ : Fin l.width) (b : Bits n),
      f (flipBit (tgtOf l₂) b ∘ inpOf l₁) = f (b ∘ inpOf l₁) := by
    intro l₁ l₂ b; congr 1; funext j
    refine Function.update_of_ne (fun he => ?_) _ _
    have hv : (l.order ⟨(finProdFinEquiv (l₁, j)).val,
        lt_of_lt_of_le (finProdFinEquiv (l₁, j)).isLt (Nat.le_trans (Nat.le_add_right _ _) l.fits)⟩).val =
      (l.order ⟨l.width * l.addressBits + l₂.val,
        lt_of_lt_of_le (Nat.add_lt_add_left l₂.isLt _) l.fits⟩).val := congrArg (Fin.val (n := n)) he
    have h2 : (finProdFinEquiv (l₁, j)).val = l.width * l.addressBits + l₂.val :=
      congrArg Fin.val (l.order.injective (Fin.ext hv))
    have := (finProdFinEquiv (l₁, j)).isLt; omega
  apply PiLp.ext; intro b
  change eval ((List.finRange l.width).flatMap _) (padState hw ψ) b = _
  rw [hact (padState hw ψ) (fun c hc => padState_clean_vanish hw ψ hc) b]
  by_cases hb : CleanAbove (m := wires) b
  · have hcf_clean : CleanAbove (m := wires)
        (condFlipList (List.finRange l.width) (fun lane c => f (c ∘ inpOf lane)) tgtOf b) := by
      intro i hi
      rw [condFlipList_spec _ (List.nodup_finRange _) _ _ htgt_inj hindep]
      rw [dite_eq_right (by rintro ⟨ln, _, he⟩; exact htgt_ge ln i hi he.symm)]
      exact hb i hi
    rw [ite_eq_left (@decide_eq_true _ (Classical.propDecidable _) hb), padState_of_clean hw _ hcf_clean, padState_of_clean hw _ hb]
    change ψ _ = ψ _
    apply congrArg ψ; apply l.basis.injective; rw [Equiv.apply_symm_apply]
    simp only [batchPermutation, Function.Involutive.toPerm, Equiv.coe_fn_symm_mk, Equiv.symm_symm, batchFlip]
    refine Prod.ext (funext fun lane => funext fun j => ?_)
      (Prod.ext (funext fun lane => ?_) (funext fun s => ?_))
    · rw [layout_basis_addr, layout_basis_addr]
      change condFlipList _ _ _ b (inpOf lane j) = b (inpOf lane j)
      rw [condFlipList_spec _ (List.nodup_finRange _) _ _ htgt_inj hindep]
      rw [dite_eq_right]; rintro ⟨ln, _, he⟩
      have hv := congrArg (Fin.val (n := n)) he; dsimp [tgtOf, inpOf, lift] at hv
      have h2 := congrArg Fin.val (l.order.injective (Fin.ext hv))
      dsimp at h2; have := (finProdFinEquiv (lane, j)).isLt; omega
    · rw [layout_basis_tgt]
      change condFlipList _ _ _ b (tgtOf lane) = _
      rw [condFlipList_spec _ (List.nodup_finRange _) _ _ htgt_inj hindep]
      have hex : ∃ ln ∈ List.finRange l.width, tgtOf ln = tgtOf lane := ⟨lane, List.mem_finRange _, rfl⟩
      rw [dite_eq_left hex, htgt_inj hex.choose_spec.2]; rfl
    · rw [layout_basis_work, layout_basis_work]
      let idx : Fin wires := l.order ⟨l.width * l.addressBits + l.width + s.val, by omega⟩
      change condFlipList _ _ _ b (lift idx) = b (lift idx)
      rw [condFlipList_spec _ (List.nodup_finRange _) _ _ htgt_inj hindep]
      rw [dite_eq_right]; rintro ⟨ln, _, he⟩
      have hv := congrArg (Fin.val (n := n)) he; dsimp [tgtOf, lift] at hv
      have h2 := congrArg Fin.val (l.order.injective (Fin.ext hv))
      have := ln.isLt; dsimp at h2; omega
  · rw [ite_eq_right (by simp [hb]), padState_clean_vanish hw _ hb]

theorem batchOracleGates_length {wires n : Nat} (hw : wires ≤ n) (l : Layout wires)
    (anc : List (Fin n)) (f : Bits l.addressBits → Bool)
    (hand : anc.Nodup) (hanc : ∀ a ∈ anc, wires ≤ a.val) (hlen : l.addressBits ≤ anc.length + 2) :
    (batchOracleGates hw l anc f).length ≤ l.width * (2 ^ l.addressBits * (4 * l.addressBits + 1)) := by
  let lift (i : Fin wires) : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hw⟩
  simpa [batchOracleGates] using flatMap_length_le (List.finRange l.width)
    (fun lane => truthTableGates
      (fun j => lift (l.order ⟨(finProdFinEquiv (lane, j)).val,
        lt_of_lt_of_le (finProdFinEquiv (lane, j)).isLt (Nat.le_trans (Nat.le_add_right _ _) l.fits)⟩))
      (lift (l.order ⟨l.width * l.addressBits + lane.val,
        lt_of_lt_of_le (Nat.add_lt_add_left lane.isLt _) l.fits⟩)) anc f)
    (2 ^ l.addressBits * (4 * l.addressBits + 1))
    (fun lane _ => by
      obtain ⟨h1, h2, h3, h4⟩ := batch_lane_disj hw l anc hanc lane
      exact (truthTableGates_spec _ _ anc f h1 h2 hand h3 h4 hlen).2.1)

theorem batchOracleGates_classical {wires n : Nat} (hw : wires ≤ n) (l : Layout wires)
    (anc : List (Fin n)) (f : Bits l.addressBits → Bool)
    (hand : anc.Nodup) (hanc : ∀ a ∈ anc, wires ≤ a.val) (hlen : l.addressBits ≤ anc.length + 2) :
    UsesOnlyClassical (batchOracleGates hw l anc f) := by
  intro g hg
  simp only [batchOracleGates, List.mem_flatMap, List.mem_finRange, true_and] at hg
  rcases hg with ⟨lane, hg'⟩
  obtain ⟨h1, h2, h3, h4⟩ := batch_lane_disj hw l anc hanc lane
  exact (truthTableGates_spec _ _ anc f h1 h2 hand h3 h4 hlen).2.2 g hg'

theorem copyRegister_length {n k : Nat} (src dst : Fin k → Fin n) (hdisj : ∀ i, src i ≠ dst i) :
    (copyRegister src dst hdisj).length = k := List.length_ofFn

theorem setConstBits_length {n k : Nat} (dst : Fin k → Fin n) (val : Bits k) :
    (setConstBits dst val).length ≤ k := by
  simpa [setConstBits] using
    (List.length_filterMap_le (fun i => if val i then some (mkX (dst i)) else none) (List.finRange k))

theorem setConstBits_actsAs {n k : Nat} (dst : Fin k → Fin n) (val : Bits k)
    (hdst : Function.Injective dst) :
    ActsAs (setConstBits dst val) (fun _ => True)
      (fun b w => if h : ∃ i : Fin k, dst i = w then Bool.xor (b w) (val h.choose) else b w) := by
  have hgen : ∀ (js : List (Fin k)),
      ActsAs (js.filterMap fun i => if val i then some (mkX (dst i)) else none) (fun _ => True)
        (condFlipList js (fun i _ => val i) dst) := by
    intro js; induction js with
    | nil => exact actsAs_nil _
    | cons i rest ih =>
      cases hvi : val i
      · simp only [List.filterMap_cons, hvi, Bool.false_eq_true, ite_false]
        exact actsAs_congr ih (fun b _ => by simp [condFlipList, condFlip, hvi])
      · simp only [List.filterMap_cons, hvi, ite_true]
        have hx := actsAs_mkX (dst i) (fun _ => True) (fun _ _ => trivial)
        exact actsAs_congr (actsAs_append hx ih (fun _ _ => trivial))
          (fun b _ => by simp [condFlipList, condFlip, hvi, Function.comp_apply])
  refine actsAs_congr (hgen (List.finRange k)) (fun b _ => funext fun w => ?_)
  rw [condFlipList_spec _ (List.nodup_finRange _) _ _ hdst (fun _ _ _ => rfl)]
  by_cases h1 : ∃ i ∈ List.finRange k, dst i = w
  · have h2 : ∃ i : Fin k, dst i = w := ⟨h1.choose, h1.choose_spec.2⟩
    rw [dite_eq_left h1, dite_eq_left h2]; congr 2; exact hdst (h1.choose_spec.2.trans h2.choose_spec.symm)
  · have h2 : ¬ ∃ i : Fin k, dst i = w := by rintro ⟨i, hi⟩; exact h1 ⟨i, List.mem_finRange i, hi⟩
    rw [dite_eq_right h1, dite_eq_right h2]

theorem setConstBits_classical {n k : Nat} (dst : Fin k → Fin n) (val : Bits k) :
    UsesOnlyClassical (setConstBits dst val) := by
  intro g hg; simp only [setConstBits, List.mem_filterMap, List.mem_finRange, true_and] at hg
  rcases hg with ⟨i, hi⟩; split at hi <;> simp at hi; subst hi; exact .inl rfl

theorem setConstBits_xhcnot {n k : Nat} (dst : Fin k → Fin n) (val : Bits k) :
    UsesOnlyXHCNOT (setConstBits dst val) := by
  intro g hg; simp only [setConstBits, List.mem_filterMap, List.mem_finRange, true_and] at hg
  rcases hg with ⟨i, hi⟩; split at hi <;> simp at hi; subst hi; exact .inl rfl

theorem copyRegister_actsAs {n k : Nat} (src dst : Fin k → Fin n)
    (hdst : Function.Injective dst) (hdisj : ∀ i j, src i ≠ dst j) :
    ActsAs (copyRegister src dst (fun i => hdisj i i)) (fun _ => True)
      (fun b w => if h : ∃ i : Fin k, dst i = w then Bool.xor (b w) (b (src h.choose)) else b w) := by
  have heq : copyRegister src dst (fun i => hdisj i i) =
      (List.finRange k).flatMap fun i => [mkCNOT (src i) (dst i) (hdisj i i)] := by
    rw [copyRegister, List.ofFn_eq_map]
    induction List.finRange k with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  rw [heq]
  have hact := actsAs_flatMap_condFlip (P := fun _ => True) (List.finRange k)
    (fun i => [mkCNOT (src i) (dst i) (hdisj i i)]) (fun i b => b (src i)) dst
    (fun i _ => actsAs_mkCNOT (src i) (dst i) (hdisj i i) _ (fun _ _ => trivial))
    (fun _ _ _ _ => trivial)
  refine actsAs_congr hact (fun b _ => funext fun w => ?_)
  rw [condFlipList_spec _ (List.nodup_finRange _) _ _ hdst
    (fun i j c => Function.update_of_ne (hdisj i j) _ _)]
  by_cases h1 : ∃ i ∈ List.finRange k, dst i = w
  · have h2 : ∃ i : Fin k, dst i = w := ⟨h1.choose, h1.choose_spec.2⟩
    rw [dite_eq_left h1, dite_eq_left h2]; congr 3; exact hdst (h1.choose_spec.2.trans h2.choose_spec.symm)
  · have h2 : ¬ ∃ i : Fin k, dst i = w := by rintro ⟨i, hi⟩; exact h1 ⟨i, List.mem_finRange i, hi⟩
    rw [dite_eq_right h1, dite_eq_right h2]

theorem copyRegister_classical {n k : Nat} (src dst : Fin k → Fin n) (hdisj : ∀ i, src i ≠ dst i) :
    UsesOnlyClassical (copyRegister src dst hdisj) := by
  intro g hg; simp only [copyRegister, List.mem_ofFn] at hg; rcases hg with ⟨i, rfl⟩; exact .inr (.inl rfl)

theorem copyRegister_xhcnot {n k : Nat} (src dst : Fin k → Fin n) (hdisj : ∀ i, src i ≠ dst i) :
    UsesOnlyXHCNOT (copyRegister src dst hdisj) := by
  intro g hg; simp only [copyRegister, List.mem_ofFn] at hg; rcases hg with ⟨i, rfl⟩; exact .inr (.inr rfl)

end NPOracle.QuantumQuery.GateCircuit
