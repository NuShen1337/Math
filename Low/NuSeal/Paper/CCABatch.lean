module

public import Paper.CCAUniform

@[expose] public section
namespace NuSeal.BatchCCA
open scoped BigOperators
variable {T C R : Type} {b τ : Nat} {p : Bool} {q d : Nat}

private theorem readTag_all (P : R → Prop) (z : Cells b τ) (key : Word b × Word b)
    (k : Word τ → Cells b τ → Draw T b τ R) (h : ∀ a z', (k a z').All P) :
    (readTag z key k).All P := by
  unfold readTag; split <;> first | apply h | exact fun a => h a _

theorem answer_all (P : R → Prop) (s : Word b) (x : Base T b τ) (z : Cells b τ)
    (r : Request b) (k : Reply T b τ → Cells b τ → Draw T b τ R)
    (h : ∀ a z', (k a z').All P) : (simAnswer s x z r k).All P := by
  cases r <;> simp only [simAnswer] <;> first | apply h | exact readTag_all _ _ _ _ (fun _ _ => h _ _)

theorem sim_all [DecidableEq C] (enc : CoreEnc T C b) (c : C) (g : Game T C b τ p q d)
    (rows : Rows T b τ) (z : Cells b τ) (ban : Option (Packet C b τ)) (P : Out b → Prop)
    (h : ∀ o : Out b, (∀ e ∈ rows, e.1 ∈ o.2) → o.2.length ≤ rows.length+q → P o) :
    (sim enc c g rows z ban).All P := by
  induction g generalizing rows z ban with
  | done v => exact h _ (fun e he => List.mem_map.mpr ⟨e,he,rfl⟩) (by simp)
  | ask s r k ih =>
    simp only [sim]; split
    · apply answer_all; intro a z'; apply ih; intro o ho hl
      exact h o ho (by omega)
    · intro x; apply answer_all; intro a z'; apply ih; intro o ho hl
      exact h o (fun e he => ho e (List.mem_cons_of_mem _ he)) (by simp at hl; omega)
  | decrypt c' k ih =>
    simp only [sim]; split
    · exact ih _ _ _ _ h
    · split
      · exact ih _ _ _ _ h
      · apply readTag_all; intro a z'; exact ih _ _ _ _ h
  | challenge m₀ m₁ k ih => exact fun hdr => ih _ _ _ _ h

private theorem mean_hit_le (o : Out b) (Q : Nat) (h : o.2.length ≤ Q) :
    (mean fun s => hit s o) ≤ Q / (2:ℝ)^b := by
  have hs : (∑ s, hit s o) = (o.2.toFinset.card : ℝ) := by
    simpa only [hit, List.mem_toFinset] using Paper.sum_indicator_mem o.2.toFinset
  have hc := o.2.toFinset_card_le.trans h
  unfold mean; rw [hs, card_word, Nat.cast_pow, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

variable [Fintype T] [Nonempty T] [DecidableEq C]

theorem single_independent (enc : CoreEnc T C b) (c : C) (g : Game T C b τ p q d) :
    (mean fun s => ev (hit s) (sim enc c g [] [] none)) ≤ q / (2:ℝ)^b := by
  rw [mean_ev, ← ev_const (sim enc c g [] [] none) ((q:ℝ)/2^b)]
  apply ev_mono_all; apply sim_all; intro o _ hl
  exact mean_hit_le o q (by simpa using hl)

variable {K A PK : Type} [Fintype K] [Nonempty K] [Fintype A] [Nonempty A]

theorem independent_branch (pub : K → PK) (enc : PK → CoreEnc T C b)
    (adv : PK → A → Game T C b τ false q d) :
    cpaBranch pub enc adv true ≤ q / (2:ℝ)^b := by
  unfold cpaBranch
  apply mean_le_const; intro w
  apply mean_le_const; intro a
  simp only [pick, ite_true]; rw [mean_comm]
  apply mean_le_const; intro s₁; rw [mean_comm]
  exact mean_le_const fun _ => single_independent _ _ _

/-- One challenge bounds the probability that the public transcript ever lists its seed. -/
theorem _root_.Solution.single_batch_reduction : SingleBatchReduction := by
  intro T C K A PK _ _ _ _ _ _ _ b τ q d pub enc adv
  have hf : cpaBranch pub enc adv false = commonEval pub enc adv hit := by
    simp only [cpaBranch,commonEval,pick,Bool.false_eq_true,ite_false,mean_const]
  rw [← hf]
  linarith [independent_branch pub enc adv,
    le_abs_self (cpaBranch pub enc adv false - cpaBranch pub enc adv true)]

end NuSeal.BatchCCA
