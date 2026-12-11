module

public import Paper.CCAWorld

@[expose] public section
namespace NuSeal.BatchCCA
variable {T C : Type} {b τ : Nat} {phase : Bool}

theorem lookup_mem {K V : Type} [DecidableEq K] {s : K} {x : V}
    {l : List (K × V)} (h : lookup s l = some x) : (s,x) ∈ l := by
  induction l with
  | nil => simp [lookup] at h
  | cons e l ih =>
    rcases e with ⟨k,v⟩; by_cases he : s = k
    · simp_all [lookup]
    · exact List.mem_cons_of_mem _ (ih (by simpa [lookup,he] using h))

structure Valid (enc : CoreEnc T C b) (dec : CoreDec C b) (star : Word b)
    (rows : Rows T b τ) (z : Cells b τ) : Prop where
  rows_ok : ∀ e ∈ rows, lookup e.1 rows = some e.2 ∧ dec (enc e.1 e.2.1) = some e.1
  hidden : lookup star rows = none
  owned : ∀ k a, lookup k z = some a → lookup k.1 rows ≠ none

namespace Valid
variable {enc : CoreEnc T C b} {dec : CoreDec C b} {star : Word b}
  {rows : Rows T b τ} {z : Cells b τ}
theorem empty : Valid enc dec star [] ([] : Cells b τ) := by
  constructor <;> simp [lookup]
theorem clear (h : Valid enc dec star rows z) (y : Word b) : lookup (star,y) z = none := by
  cases e : lookup (star,y) z with
  | none => rfl
  | some a => exact False.elim (h.owned _ _ e h.hidden)
theorem add_tag (h : Valid enc dec star rows z) {k : Word b × Word b}
    (listed : lookup k.1 rows ≠ none) (a : Word τ) : Valid enc dec star rows ((k,a)::z) := by
  refine ⟨h.rows_ok,h.hidden,?_⟩
  intro j v e; by_cases he : j = k
  · simpa [he] using listed
  · exact h.owned _ _ (by simpa [lookup,he] using e)
theorem add_row (h : Valid enc dec star rows z) {s : Word b} {x : Base T b τ}
    (ne : s ≠ star) (fresh : lookup s rows = none) (good : dec (enc s x.1) = some s) :
    Valid enc dec star ((s,x)::rows) z := by
  refine ⟨?_,by simpa [lookup,Ne.symm ne] using h.hidden,?_⟩
  · intro e he; rcases List.mem_cons.mp he with rfl | he
    · simp [lookup,good]
    · obtain ⟨hk,hd⟩ := h.rows_ok e he
      have hn : e.1 ≠ s := by intro eq; rw [eq,fresh] at hk; contradiction
      exact ⟨by simpa [lookup,hn] using hk,hd⟩
  · intro k a ha; by_cases e : k.1 = s <;> simp_all [lookup,h.owned k a ha]
end Valid

theorem ind_le_of_imp {a c : Bool} (h : a = true → c = true) : indicator a ≤ indicator c := by
  cases a <;> cases c <;> simp_all [indicator]

variable [Fintype T] [Nonempty T] [DecidableEq C]

omit [Fintype T] [Nonempty T] in
theorem accepted_fields (enc : CoreEnc T C b) (dec : CoreDec C b)
    {s : Word b} (u : BaseTab T b τ) (t : TagTab b τ) (ban : Option (Packet C b τ))
    (c : Packet C b τ) (hd : dec c.core = some s)
    (ha : (actualOpen enc dec u t ban c).isSome = true) :
    c.core = enc s (u s).1 ∧ c.confirmation = (u s).2.1 ∧ c.auth = t (s,c.masked) := by
  by_contra hn; simp [actualOpen,openPacket,hd,hn] at ha

omit [Nonempty T] in
theorem listed_reply (enc : CoreEnc T C b) (dec : CoreDec C b) (star : Word b) (rt : T)
    (v : View b τ phase) (r : Rows T b τ) (z : Cells b τ) (c : Packet C b τ)
    (ok : Valid enc dec star r z) (allowed : v.ban (enc star rt) ≠ some c)
    {s : Word b} {x : Base T b τ} (hc : candidate enc c r = some (s,x))
    (F : Option (Word b) → Test T b τ) :
    E v star rt r z (fun u t => F (actualOpen enc dec u t (v.ban (enc star rt)) c) u t) =
    E v star rt r z (fun u t => F (if c.auth = t (s,c.masked) then some (c.masked ^^^ x.2.2) else none) u t) := by
  obtain ⟨hk,hd⟩ := ok.rows_ok _ (List.mem_of_find?_eq_some hc)
  have hh := List.find?_some hc
  have hm : enc s x.1 = c.core ∧ x.2.1 = c.confirmation := of_decide_eq_true hh
  have ne : s ≠ star := by intro he; simp [he,ok.hidden] at hk
  apply E_known_row v rt z ne hk; intro u t hu
  simp [actualOpen,openPacket,allowed,← hm.1,hd,hu,hm.2]

private theorem fresh_confirm (v : View b τ phase) {star s : Word b} (rt : T)
    (r : Rows T b τ) (z : Cells b τ) (a : Word τ) (ne : s ≠ star) (fresh : lookup s r = none) :
    E v star rt r z (fun u _ => indicator (decide ((u s).2.1 = a))) = 1/(2:ℝ)^τ := by
  rw [E_row v star s rt r z _ fresh]
  calc
    _ = mean fun x : Base T b τ => indicator (decide (x.2.1 = a)) := by
      apply mean_congr; intro x
      rw [← E_const v star rt ((s,x)::r) z (indicator (decide (x.2.1 = a)))]
      apply E_known_row v (x := x) rt z ne (by simp [lookup]); intro u t hu; rw [hu]
    _ = _ := by
      rw [mean_snd (fun x : Word τ × Word b => indicator (decide (x.1 = a))),
        mean_fst (fun j : Word τ => indicator (decide (j = a)))]
      exact mean_eq_bit a

private theorem hidden_pre_confirm (star : Word b) (rt : T) (r : Rows T b τ)
    (z : Cells b τ) (a : Word τ) :
    E .pre star rt r z (fun u _ => indicator (decide ((u star).2.1 = a))) = 1/(2:ℝ)^τ := by
  simp [E, world, mean_eq_bit]

private theorem hidden_post_tag (star m : Word b) (h : Header b τ) (rt : T) (r : Rows T b τ)
    (z : Cells b τ) (y : Word b) (a : Word τ) (ne : y ≠ h.2.1) (fresh : lookup (star,y) z = none) :
    E (.post m h) star rt r z (fun _ t => indicator (decide (t (star,y) = a))) = 1/(2:ℝ)^τ := by
  have hn : (star,y) ≠ (star,h.2.1) := fun he => ne (congrArg Prod.snd he)
  unfold E world; simp [pinned, Function.update_of_ne hn,overlay,fresh]
  rw [mean_reveal (star,y)]; simp [mean_eq_bit]

private theorem hidden_same (enc : CoreEnc T C b) (dec : CoreDec C b) (star m : Word b)
    (h : Header b τ) (rt : T) (r : Rows T b τ) (z : Cells b τ) (c : Packet C b τ)
    (hd : dec c.core = some star) (same : c.masked = h.2.1) :
    E (.post m h) star rt r z (fun u t => indicator (actualOpen enc dec u t (some (headerPacket (enc star rt) h)) c).isSome) = 0 := by
  have point (u : BaseTab T b τ) (t : TagTab b τ) :
      indicator (actualOpen enc dec (Function.update (overlay r u) star (rt,h.1,m ^^^ h.2.1))
        (pinned (some ((star,h.2.1),h.2.2)) (overlay z t)) (some (headerPacket (enc star rt) h)) c).isSome = 0 := by
    by_cases block : some (headerPacket (enc star rt) h) = some c
    · simp [actualOpen,block,indicator]
    · have hn : ¬(c.core = enc star rt ∧ c.confirmation = h.1 ∧ c.auth = h.2.2) := by
        rintro ⟨hc,ha,hz⟩; apply block; apply congrArg some; cases c
        simp only [headerPacket,Packet.mk.injEq]; exact ⟨hc.symm,ha.symm,same.symm,hz.symm⟩
      simp [actualOpen,block,openPacket,hd,same,pinned,hn,indicator]
  simp only [E,world,point,mean_const]

/-- The probability charge for one specified unlisted decryption on the simulated
path. Earlier rejected probes put no conditions on the unrevealed table. -/
theorem missing_bound (enc : CoreEnc T C b) (dec : CoreDec C b) (star : Word b) (rt : T)
    (v : View b τ phase) (r : Rows T b τ) (z : Cells b τ) (c : Packet C b τ)
    (ok : Valid enc dec star r z) (miss : candidate enc c r = none) :
    E v star rt r z (fun u t => indicator (actualOpen enc dec u t (v.ban (enc star rt)) c).isSome) ≤ 1/(2:ℝ)^τ := by
  have zero_le : (0:ℝ) ≤ 1/2^τ := by positivity
  cases hd : dec c.core with
  | none =>
    apply le_trans _ zero_le
    rw [← E_const v star rt r z 0]; apply E_mono; intro u t
    simp [actualOpen,openPacket,hd,indicator]
  | some s =>
    have confirm := E_mono v star rt r z (fun u t =>
      ind_le_of_imp (fun ha => decide_eq_true (accepted_fields enc dec u t (v.ban (enc star rt)) c hd ha).2.1.symm))
    by_cases eq : s = star
    · subst s; cases v with
      | pre => exact confirm.trans_eq (hidden_pre_confirm _ _ _ _ _)
      | post m hdr =>
        by_cases hy : c.masked = hdr.2.1
        · exact (hidden_same enc dec star m hdr rt r z c hd hy).le.trans zero_le
        · apply le_trans _ (hidden_post_tag star m hdr rt r z c.masked c.auth hy (ok.clear _)).le
          apply E_mono; intro u t; apply ind_le_of_imp; intro ha
          exact decide_eq_true (accepted_fields enc dec u t _ c hd ha).2.2.symm
    · cases hk : lookup s r with
      | none => exact confirm.trans_eq (fresh_confirm v rt r z c.confirmation eq hk)
      | some x =>
        apply le_trans _ zero_le; apply Eq.le
        rw [← E_const v star rt r z 0]
        apply E_known_row v rt z eq hk; intro u t hu
        have hn := (List.find?_eq_none.mp miss) _ (lookup_mem hk)
        by_cases ha : (actualOpen enc dec u t (v.ban (enc star rt)) c).isSome = true
        · obtain ⟨h₁,h₂,_⟩ := accepted_fields enc dec u t _ c hd ha
          rw [hu] at h₁ h₂; exact False.elim (hn (decide_eq_true ⟨h₁.symm,h₂.symm⟩))
        · simp [indicator,ha]

end NuSeal.BatchCCA
