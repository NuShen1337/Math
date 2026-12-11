import Paper.Alternation

namespace NPOracle

variable {n k : Nat} {G : SignedDAG n} {g : Transcript n → Bool}

theorem bottom_respects : Respects G (bottomSystem n) := fun _ _ _ _ h => h

theorem below_from_bottom (F : System n) : Below (bottomSystem n) F := fun _ _ h => h.elim

theorem run_bottom : run (bottomSystem n) = zeroTranscript n := by
  apply runs_unique (run_spec _)
  intro i
  simp [bottomSystem, zeroTranscript]

theorem activation_extends {F J : System n} (h : Activation G F J) : Below F J := by
  obtain ⟨x, i, _, _, rfl⟩ := h
  intro j y ht
  exact Or.inl ht

theorem activation_respects_step {F J : System n} (hF : Respects G F)
    (h : Activation G F J) : Respects G J := by
  obtain ⟨x, i, _, _, rfl⟩ := h
  exact activate_respects hF x i

theorem activation_increases {F J : System n} (h : Activation G F J) :
    binaryValue (run F) < binaryValue (run J) := by
  obtain ⟨x, i, hx, hi, rfl⟩ := h
  have hxe : run F = x := runs_unique (run_spec F) hx
  rw [hxe]
  exact activation_progress x i hx hi _ (run_spec _)

theorem countedActivation_append {F J H : System n} {k l : Nat}
    (h : CountedActivation G g F J k) (h' : CountedActivation G g J H l) :
    CountedActivation G g F H (k + l) := by
  induction h with
  | refl => simpa only [Nat.zero_add] using h'
  | cons hs _ ih =>
    rw [Nat.add_assoc]
    exact .cons hs (ih h')

theorem countedActivation_extends {F H : System n} {k : Nat}
    (h : CountedActivation G g F H k) : Below F H := by
  induction h with
  | refl => exact fun _ _ hp => hp
  | cons hs _ ih => exact fun i p hp => ih i p (activation_extends hs i p hp)

theorem countedActivation_respects {F H : System n} {k : Nat}
    (h : CountedActivation G g F H k) (hF : Respects G F) : Respects G H := by
  induction h with
  | refl => exact hF
  | cons hs _ ih => exact ih (activation_respects_step hF hs)

theorem countedActivation_of_chain {F H : System n} (h : ActivationChain G F H) :
    ∃ k, CountedActivation G g F H k := by
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | cons hs _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨_, .cons hs hk⟩

theorem countedActivation_binary_bound {F H : System n} {k : Nat}
    (h : CountedActivation G g F H k) :
    binaryValue (run F) + k ≤ binaryValue (run H) := by
  induction h with
  | refl => simp
  | @cons F J H k hs _ ih =>
    have hi := activation_increases hs
    have hc : OutputChange g F J ≤ 1 := by
      unfold OutputChange
      split <;> omega
    omega

private theorem has_cost_if_output_differs {F H : System n} {k : Nat}
    (h : CountedActivation G g F H k) (hd : g (run F) ≠ g (run H)) : 0 < k := by
  induction h with
  | refl => exact False.elim (hd rfl)
  | @cons F J H k _ _ ih =>
    by_cases he : g (run F) = g (run J)
    · have h := ih (fun he' => hd (he.trans he'))
      simp [OutputChange, he, h]
    · simp [OutputChange, he]
      omega

/-- Refine each segment of a system chain while keeping its endpoint transcript. -/
theorem simulate_alternating_chain (F : Fin (k + 1) → System n) (C : System n)
    (hchain : SystemChain F) (hcompat : ∀ a, Respects G (F a))
    (hflip : ∀ i : Fin k, g (run (F i.castSucc)) ≠ g (run (F i.succ)))
    (hc : Respects G C) (hle : Below C (F 0)) (he : run C = run (F 0)) :
    ∃ J l, Respects G J ∧ Below J (F (Fin.last k)) ∧ run J = run (F (Fin.last k)) ∧
      CountedActivation G g C J l ∧ k ≤ l := by
  induction k generalizing C with
  | zero =>
    refine ⟨C, 0, hc, ?_, ?_, .refl C, Nat.le_refl _⟩
    · exact hle
    · exact he
  | succ k ih =>
    let tail (i : Fin (k + 1)) := F i.succ
    have h01 : (0 : Fin (k + 2)) ≤ (0 : Fin (k + 1)).succ := Nat.zero_le _
    have htarget : Below C (tail 0) := fun i p hp => hchain _ _ h01 i p (hle i p hp)
    obtain ⟨D, hD, hbelow, hpath, hsame⟩ := activation_normal_form G C (tail 0) hc
      (hcompat _) htarget
    obtain ⟨a, hcost⟩ := countedActivation_of_chain (g := g) hpath
    have hdiff : g (run C) ≠ g (run D) := by rw [he, hsame]; exact hflip 0
    have hpos := has_cost_if_output_differs hcost hdiff
    obtain ⟨J, b, hJ, hJbelow, hJsame, hJcost, hb⟩ :=
      ih tail D (fun i j hij => hchain _ _ (Fin.succ_le_succ_iff.mpr hij)) (fun i => hcompat i.succ)
        (fun i => hflip i.succ) hD hbelow hsame
    exact ⟨J, a + b, hJ, hJbelow, hJsame, countedActivation_append hcost hJcost, by omega⟩

theorem activation_value_exists (F H : System n) (h : Below F H) :
    ∃ l, IsActivationValue G g F H l := by
  let P := fun l => ∃ J, Below J H ∧ CountedActivation G g F J l
  have h₀ : P 0 := ⟨F, h, .refl F⟩
  obtain ⟨l, hl, _, hmax⟩ := largestBelow P (2 ^ n) 0 (Nat.zero_le _) h₀
  refine ⟨l, hl, fun J k hj hk => hmax k ⟨J, hj, hk⟩ ?_⟩
  have hpos := countedActivation_binary_bound hk
  have hbound := binary_bound (run J)
  omega

private theorem rank_bottom_zero : IsRank G g (bottomSystem n) 0 := by
  constructor
  · refine ⟨fun _ => bottomSystem n, fun _ => zeroTranscript n, rfl, fun i => Fin.elim0 i,
      fun _ _ _ => below_from_bottom _, fun _ => ⟨bottom_respects, below_from_bottom _, ?_⟩⟩
    rw [← run_bottom]
    exact run_spec _
  · intro k hk
    obtain ⟨v, _, ha, _, hv⟩ := (rank_certificate _ _ _ bottom_respects k).mp hk
    have hz (j : Fin (k + 1)) : v j = zeroTranscript n := by
      funext i
      cases hi : v j i
      · rfl
      · exact (hv j i i.isLt hi).elim
    by_cases he : k = 0
    · omega
    · let i : Fin k := ⟨0, by omega⟩
      have h := ha i
      rw [hz i.castSucc, hz i.succ] at h
      exact (h rfl).elim

private theorem cost_le_rank_diff {F J : System n} {k a b : Nat} (hF : Respects G F)
    (h : CountedActivation G g F J k) (hstart : IsRank G g F a) (hend : IsRank G g J b) :
    a + k ≤ b := by
  induction h generalizing a b with
  | refl => simpa only [Nat.add_zero] using hend.2 _ hstart.1
  | @cons F D J k hs hp ih =>
    have hd := activation_respects_step hF hs
    obtain ⟨r, hr⟩ := rank_exists G g D hd
    have hrb := ih hd hr hend
    have har := hr.2 _ (rank_monotone (activation_extends hs) hstart.1)
    have hc : a + OutputChange g F D ≤ r := by
      unfold OutputChange
      split
      · omega
      · rename_i hne
        by_cases he : a = r
        · have h₁ := rank_output hF hstart
          have h₂ := rank_output hd hr
          exact False.elim (hne (h₁.trans (he ▸ h₂.symm)))
        · omega
    omega

theorem activation_bottom_rank {H : System n} {k : Nat}
    (hr : IsRank G g H k) : IsActivationValue G g (bottomSystem n) H k := by
  have upper (J : System n) (m : Nat) (hJ : Below J H)
      (h : CountedActivation G g (bottomSystem n) J m) : m ≤ k := by
    have hvalid : Respects G J := countedActivation_respects h bottom_respects
    obtain ⟨q, hq⟩ := rank_exists G g J hvalid
    have hmq : m ≤ q := by
      simpa only [Nat.zero_add] using cost_le_rank_diff bottom_respects h rank_bottom_zero hq
    exact Nat.le_trans hmq (hr.2 _ (rank_monotone hJ hq.1))
  obtain ⟨F, v, h₀, hflip, hchain, hvalid⟩ := hr.1
  have hrun (i) : run (F i) = v i := runs_unique (run_spec _) (hvalid i).2.2
  obtain ⟨J, l, _, hJ, _, hp, hk⟩ :=
    simulate_alternating_chain F (bottomSystem n) hchain (fun a => (hvalid a).1)
      (fun i => by rw [hrun, hrun]; exact hflip i) bottom_respects (below_from_bottom _)
      (by rw [run_bottom, hrun, h₀])
  have hbelow : Below J H := fun i p hp => (hvalid (Fin.last k)).2.1 i p (hJ i p hp)
  have he : l = k := Nat.le_antisymm (upper J l hbelow hp) hk
  exact ⟨⟨J, hbelow, he ▸ hp⟩, upper⟩

noncomputable def activationValue (G : SignedDAG n) (g : Transcript n → Bool) (F : System n) : Nat :=
  Classical.choose (activation_value_exists (G := G) (g := g) F (topSystem n) (fun _ _ _ => trivial))

theorem activationValue_spec (F : System n) :
    IsActivationValue G g F (topSystem n) (activationValue G g F) :=
  Classical.choose_spec
    (activation_value_exists (G := G) (g := g) F (topSystem n) (fun _ _ _ => trivial))

theorem activationValue_rec (F : System n) :
    activationValue G g F = (activationOptions G g (activationValue G g) F).max?.getD 0 := by
  let V := activationValue G g
  let opts := activationOptions G g V F
  have member_le (x : Nat) (hx : x ∈ opts) : x ≤ V F := by
    unfold opts activationOptions at hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    split
    · rename_i hi
      let J := Activate G F (run F) i
      obtain ⟨H, hb, h⟩ := (activationValue_spec (G := G) (g := g) J).1
      exact (activationValue_spec F).2 H _ hb (.cons ⟨run F, i, run_spec F, hi, rfl⟩ h)
    · exact Nat.zero_le _
  have hle : opts.max?.getD 0 ≤ V F := by
    cases hs : opts.max? with
    | none => exact Nat.zero_le _
    | some l => exact member_le l (List.max?_eq_some_iff.mp hs).1
  apply Nat.le_antisymm _ hle
  have count_le {H : System n} {k : Nat} (hH : Below H (topSystem n))
      (hp : CountedActivation G g F H k) : k ≤ opts.max?.getD 0 := by
    cases hp with
    | refl => exact Nat.zero_le _
    | @cons _ J H k hs h =>
      obtain ⟨x, i, hx, hi, rfl⟩ := hs
      have hxe : x = run F := runs_unique hx (run_spec F)
      subst x
      have hc := (activationValue_spec (G := G) (g := g) (Activate G F (run F) i)).2 H k hH h
      have hm : OutputChange g F (Activate G F (run F) i) + V (Activate G F (run F) i) ∈ opts := by
        unfold opts activationOptions
        exact List.mem_map.mpr ⟨i, List.mem_finRange i, ite_eq_left hi⟩
      exact Nat.le_trans (Nat.add_le_add_left hc _) (List.le_max?_getD_of_mem hm)
  obtain ⟨H, hH, hp⟩ := (activationValue_spec (G := G) (g := g) F).1
  exact count_le hH hp

theorem activationValue_bottom {k : Nat} (hr : IsRank G g (topSystem n) k) :
    activationValue G g (bottomSystem n) = k := by
  have h₁ := activationValue_spec (G := G) (g := g) (bottomSystem n)
  have h₂ := activation_bottom_rank hr
  obtain ⟨J₁, hb₁, hp₁⟩ := h₁.1
  obtain ⟨J₂, hb₂, hp₂⟩ := h₂.1
  exact Nat.le_antisymm (h₂.2 J₁ _ hb₁ hp₁) (h₁.2 J₂ _ hb₂ hp₂)

end NPOracle
