module

public import Paper.CCADecrypt

@[expose] public section
namespace NuSeal.BatchCCA
variable {T C : Type} {b τ : Nat} {p : Bool} [DecidableEq C] [Fintype T] [Nonempty T]

noncomputable def loss (τ q d : Nat) (δ : ℝ) : ℝ := q * δ + d * (1/(2:ℝ)^τ)
noncomputable def credit (s : Word b) (score : Bool → ℝ) (o : Out b) := score o.1 + hit s o

theorem mean_shift {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) (c : ℝ) :
    (mean fun a => f a+c) = mean f+c := (mean_add f _).trans (by rw [mean_const])

private theorem ev_lower {R : Type} (x : Draw T b τ R) (pay : R → ℝ) (c : ℝ)
    (h : ∀ r, c ≤ pay r) : c ≤ ev pay x := by
  induction x with
  | ret r => exact h r
  | row k ih | tag k ih | header k ih =>
    exact (mean_const c).symm.le.trans (mean_mono ih)

omit [DecidableEq C] [Nonempty T] in
private theorem tag_step (enc : CoreEnc T C b) (dec : CoreDec C b) (star : Word b)
    (rt : T) (v : View b τ p) (r : Rows T b τ) (z : Cells b τ) (key : Word b × Word b)
    (ok : Valid enc dec star r z) (listed : lookup key.1 r ≠ none)
    (F : Word τ → Test T b τ) (next : Word τ → Cells b τ → Draw T b τ (Out b))
    (pay : Out b → ℝ) (L : ℝ)
    (ih : ∀ a z', Valid enc dec star r z' → E v star rt r z' (F a) ≤ ev pay (next a z')+L) :
    E v star rt r z (fun u t => F (t key) u t) ≤ ev pay (readTag z key next)+L := by
  have ne : key.1 ≠ star := fun he => listed (he ▸ ok.hidden)
  cases hk : lookup key z with
  | some a =>
    rw [E_known_tag v rt r ne hk (g := F a) (fun _ _ h => by rw [h])]
    simpa [readTag,hk] using ih a z ok
  | none =>
    rw [E_tag v star rt r z key _ hk]
    simp only [readTag,hk,ev,← mean_shift]
    apply mean_mono; intro a
    rw [E_known_tag v rt r (a := a) ne (z := (key,a)::z) (by simp [lookup])
      (g := F a) (fun _ _ h => by rw [h])]
    exact ih _ _ (ok.add_tag listed _)

omit [DecidableEq C] [Nonempty T] in
private theorem ask_step (enc : CoreEnc T C b) (dec : CoreDec C b) (star s : Word b)
    (rt : T) (v : View b τ p) (r : Rows T b τ) (z : Cells b τ) (x : Base T b τ)
    (req : Request b) (ok : Valid enc dec star r z) (ne : s ≠ star) (hk : lookup s r = some x)
    (F : Reply T b τ → Test T b τ) (next : Reply T b τ → Cells b τ → Draw T b τ (Out b))
    (pay : Out b → ℝ) (L : ℝ)
    (ih : ∀ a z', Valid enc dec star r z' → E v star rt r z' (F a) ≤ ev pay (next a z')+L) :
    E v star rt r z (fun u t => F (answer s (u s) t req) u t) ≤
      ev pay (simAnswer s x z req next)+L := by
  rw [E_known_row v rt z ne hk (g := fun u t => F (answer s x t req) u t) (fun _ _ h => by rw [h])]
  cases req with
  | coins | confirm | pad => exact ih _ _ ok
  | tag y =>
    exact tag_step enc dec star rt v r z (s,y) ok (by simp [hk])
      (fun a => F (.inr (.inl a))) (fun a => next (.inr (.inl a))) pay L
      (fun a z' hz => ih (.inr (.inl a)) z' hz)

omit [DecidableEq C] [Nonempty T] in
private theorem charge_row (enc : CoreEnc T C b) (dec : CoreDec C b) (s : Word b) :
    (mean fun x : Base T b τ => indicator (decide (dec (enc s x.1) ≠ some s))) =
    mean fun t : T => indicator (decide (dec (enc s t) ≠ some s)) := by
  exact mean_fst (fun t => indicator (decide (dec (enc s t) ≠ some s)))

/-- Conditional expectation induction on every operation of the two-stage game.
The common public experiment pays once if its hidden seed ever becomes listed. -/
theorem adaptive_bound (enc : CoreEnc T C b) (dec : CoreDec C b) (star : Word b) (rt : T)
    (β : Bool) (δ : ℝ) (δ₀ : 0 ≤ δ)
    (error : ∀ s, (mean fun t : T => indicator (decide (dec (enc s t) ≠ some s))) ≤ δ)
    (score : Bool → ℝ) (lo : ∀ x, 0 ≤ score x) (hi : ∀ x, score x ≤ 1)
    {q d} (g : Game T C b τ p q d) (v : View b τ p) (r : Rows T b τ) (z : Cells b τ)
    (ok : Valid enc dec star r z) :
    E v star rt r z (fun u t => score (realRun enc dec u t star β g (v.ban (enc star rt)))) ≤
      ev (credit star score) (sim enc (enc star rt) g r z (v.ban (enc star rt))) + loss τ q d δ := by
  have pos (o : Out b) : 0 ≤ credit star score o := add_nonneg (lo _) (ind_range _).1
  have L₀ (q d : Nat) : 0 ≤ loss τ q d δ := by unfold loss; positivity
  have upper {phase} (view : View b τ phase) (rs : Rows T b τ) (zs : Cells b τ) (f : BaseTab T b τ → TagTab b τ → Bool) :
      E view star rt rs zs (fun u t => score (f u t)) ≤ 1 :=
    (E_mono view star rt rs zs (g := fun _ _ => 1) (fun _ _ => hi _)).trans_eq (E_const ..)
  induction g generalizing r z with
  | @done phase q d val =>
    simp only [realRun,sim,ev,E_const,credit,hit]; linarith [(ind_range (decide (star ∈ r.map Prod.fst))).1,L₀ q d]
  | @ask phase q d s req k ih =>
    by_cases he : s = star
    · subst s
      apply (upper v r z _).trans
      apply le_trans _ (le_add_of_nonneg_right (L₀ _ _))
      rw [← ev_const (sim enc (enc star rt) (.ask star req k) r z (v.ban (enc star rt))) 1]
      apply ev_mono_all
      simp only [sim,ok.hidden,Draw.All]; intro x
      apply answer_all; intro a z'; apply sim_all; intro o incl _
      have listed := incl (star,x) (List.mem_cons_self ..)
      simp only [credit,hit,listed,decide_true,indicator,ite_true]; linarith [lo o.1]
    · let F (a : Reply T b τ) : Test T b τ := fun u t =>
        score (realRun enc dec u t star β (k a) (v.ban (enc star rt)))
      let N (rs : Rows T b τ) (a : Reply T b τ) (zs : Cells b τ) :=
        sim enc (enc star rt) (k a) rs zs (v.ban (enc star rt))
      change E v star rt r z (fun u t => F (answer s (u s) t req) u t) ≤ _
      have step (rs : Rows T b τ) (x : Base T b τ) (valid : Valid enc dec star rs z) (hk : lookup s rs = some x) :=
        ask_step enc dec star s rt v rs z x req valid he hk F (N rs) (credit star score) (loss τ q d δ)
          (fun a z' hz => ih a v rs z' hz)
      cases hk : lookup s r with
      | some x =>
        simp only [sim,hk]
        apply (step r x ok hk).trans
        unfold loss; push_cast; linarith
      | none =>
        rw [E_row v star s rt r z _ hk]
        simp only [sim,hk,ev]
        let pay (x : Base T b τ) := ev (credit star score) (simAnswer s x z req (N ((s,x)::r)))
        let bad (x : Base T b τ) := indicator (decide (dec (enc s x.1) ≠ some s))
        have bound (x : Base T b τ) :
            E v star rt ((s,x)::r) z (fun u t => F (answer s (u s) t req) u t)
              ≤ (pay x + loss τ q d δ) + bad x := by
          by_cases good : dec (enc s x.1) = some s
          · simpa [pay,bad,good,indicator] using step _ x (ok.add_row he hk good) (by simp [lookup])
          · have small := upper v ((s,x)::r) z (fun u t => realRun enc dec u t star β
                  (k (answer s (u s) t req)) (v.ban (enc star rt)))
            have hp : 0 ≤ pay x := ev_lower _ _ 0 pos
            simp only [bad,good,ne_eq,not_false_eq_true,decide_true,indicator,ite_true]
            exact small.trans (by linarith [L₀ q d])
        have h := mean_mono bound
        rw [mean_add,mean_shift] at h
        have hb : mean bad ≤ δ := (charge_row (τ := τ) enc dec s).le.trans (error s)
        change _ ≤ mean pay + loss τ (q+1) d δ
        have hl : loss τ (q+1) d δ = loss τ q d δ + δ := by unfold loss; push_cast; ring
        rw [hl]; linarith
  | @decrypt phase q d c k ih =>
    let ban := v.ban (enc star rt)
    let F (a : Option (Word b)) : Test T b τ := fun u t => score (realRun enc dec u t star β (k a) ban)
    let N (a : Option (Word b)) (zs : Cells b τ) := sim enc (enc star rt) (k a) r zs ban
    have hl : loss τ q (d+1) δ = loss τ q d δ + 1/(2:ℝ)^τ := by unfold loss; push_cast; ring
    change E v star rt r z (fun u t => F (actualOpen enc dec u t ban c) u t) ≤ _
    by_cases block : ban = some c
    · simp only [actualOpen,block,ite_true]
      have h := ih none v r z ok
      change v.ban (enc star rt) = some c at block
      simp only [sim,block,ite_true,hl]
      exact h.trans (by rw [block]; linarith [show 0 ≤ 1/(2:ℝ)^τ by positivity])
    · cases hc : candidate enc c r with
      | none =>
        let B : Test T b τ := fun u t => indicator (actualOpen enc dec u t ban c).isSome
        have rival (u : BaseTab T b τ) (t : TagTab b τ) :
            F (actualOpen enc dec u t ban c) u t ≤ F none u t + B u t := by
          cases h : actualOpen enc dec u t ban c with
          | none => simp [B,h,indicator]
          | some a =>
            simp [B,h,indicator]
            exact (hi _).trans (by linarith [lo (realRun enc dec u t star β (k none) ban)])
        have h := E_mono v star rt r z rival
        rw [E_add] at h
        have hb : E v star rt r z B ≤ 1/(2:ℝ)^τ := missing_bound enc dec star rt v r z c ok hc
        have hn : E v star rt r z (F none) ≤ ev (credit star score) (N none z)+loss τ q d δ := ih none v r z ok
        change v.ban (enc star rt) ≠ some c at block
        simp only [sim,block,ite_false,hc,hl]; change _ ≤ ev _ (N none z)+_
        linarith
      | some e =>
        obtain ⟨s,x⟩ := e
        rw [listed_reply enc dec star rt v r z c ok block hc F]
        have hk := (ok.rows_ok _ (List.mem_of_find?_eq_some hc)).1
        let out (a : Word τ) := if c.auth = a then some (c.masked ^^^ x.2.2) else none
        have step := tag_step enc dec star rt v r z (s,c.masked) ok (by rw [show (s,c.masked).1=s from rfl,hk]; simp)
          (fun a => F (out a)) (fun a zs => N (out a) zs) (credit star score) (loss τ q d δ)
          (fun a zs hv => ih (out a) v r zs hv)
        change v.ban (enc star rt) ≠ some c at block
        simp only [sim,block,ite_false,hc,hl]
        exact step.trans (by linarith [show 0 ≤ 1/(2:ℝ)^τ by positivity])
  | @challenge q d m₀ m₁ k ih =>
    cases v
    let m := pick β m₀ m₁
    let F (c : Packet C b τ) : Test T b τ := fun u t => score (realRun enc dec u t star β (k c) (some c))
    change E .pre star rt r z (fun u t => F (honest enc u t star m) u t) ≤ _
    rw [program_header enc star m rt r z ok.clear F]
    simp only [sim,ev,← mean_shift]
    exact mean_mono fun hdr => ih (headerPacket (enc star rt) hdr) (.post m hdr) r z ok

end NuSeal.BatchCCA
