import Theoretical.Reverse.ReverseGameR3Model
import Theoretical.Reverse.ReverseGameR1
import Theoretical.Reverse.ReverseGameR2
import Theoretical.Games.GameDAG
import Mathlib.Basic.Real.Basic

namespace NPOracle.ReverseGame

open TwoProverGame ClockedLayout ThresholdEncoding ActualRankEncoding

/-! ### Exact rank value helpers -/

theorem exactRankVal_unique {n : Nat} {G : SignedDAG n} {g : Transcript n → Bool} {H : System n}
    {u v : Nat} (hu : IsRank G g H u) (hv : IsRank G g H v) : u = v :=
  Nat.le_antisymm (hv.2 u hu.1) (hu.2 v hv.1)

theorem exactRankVal_spec {n : Nat} {G : SignedDAG n} {g : Transcript n → Bool} {H : System n}
    (hres : Respects G H) : IsRank G g H (exactRankVal G g H) := by
  have hex := rank_exists G g H hres
  unfold exactRankVal
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem exactRankVal_eq {n : Nat} {G : SignedDAG n} {g : Transcript n → Bool} {H : System n}
    (hres : Respects G H) {k : Nat} (hk : IsRank G g H k) : exactRankVal G g H = k :=
  exactRankVal_unique (exactRankVal_spec hres) hk

theorem exactGlobalRankVal_spec (I : GlobalRankEncoding.Instance) :
    IsRank I.signs.graph I.outputCircuit.eval (topSystem I.queries) (exactGlobalRankVal I) :=
  exactRankVal_spec (fun _ _ _ _ _ => trivial)

theorem exactActualRankVal_spec (I : ActualRankEncoding.Instance)
    (hres : Respects I.signs.graph I.system) :
    IsRank I.signs.graph I.outputCircuit.eval I.system (exactActualRankVal I) := by
  unfold exactActualRankVal
  rw [ite_eq_left hres]
  exact exactRankVal_spec hres

theorem exactRankVal_lt_two_pow {n : Nat} {G : SignedDAG n} {g : Transcript n → Bool} {H : System n}
    {k : Nat} (hres : Respects G H) (hk : IsRank G g H k) : k < 2 ^ n :=
  rank_bound hres hk.1

/-! ### `compileGameToRank`: standalone `GameToRank` semantics and size -/

private theorem binaryTranscript_init {r : Nat} (t : Nat) (k : Fin r) :
    binaryTranscript (r + 1) (2 * t) ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = binaryTranscript r t k := by
  induction r with
  | zero => exact k.elim0
  | succ r ih =>
    cases k using Fin.cases with
    | zero =>
      change decide (2 ^ (r + 1) ≤ (2 * t) % 2 ^ (r + 1 + 1)) =
        decide (2 ^ r ≤ t % 2 ^ (r + 1))
      rw [show 2 ^ (r + 1 + 1) = 2 * 2 ^ (r + 1) from Nat.pow_succ',
          Nat.mul_mod_mul_left,
          show 2 ^ (r + 1) = 2 * 2 ^ r from Nat.pow_succ']
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
    | succ j => exact ih j

private theorem clockCode_value {r : Nat} (t : Fin (2 ^ r)) (p : Bool) :
    binaryValue (GameDAG.clockCode t p) = 2 * t.val + if p then 1 else 0 := by
  unfold GameDAG.clockCode
  rw [binaryValue_encode, Nat.mod_eq_of_lt]
  have ht := t.isLt; rw [Nat.pow_succ]; cases p <;> simp <;> omega

private theorem clockCode_last {r : Nat} (t : Fin (2 ^ r)) (p : Bool) :
    GameDAG.clockCode t p (Fin.last r) = p := by
  unfold GameDAG.clockCode
  rw [binaryTranscript_last]
  cases p <;> simp

private theorem clockCode_of_phase_false {r : Nat} (u : Transcript (r + 1)) (hp : u (Fin.last r) = false) :
    u = GameDAG.clockCode ⟨binaryValue u / 2, by
      have h := binary_bound u; rw [Nat.pow_succ] at h; omega⟩ false := by
  have hev : binaryValue u % 2 = 0 := by
    have hlast := binaryTranscript_last r (binaryValue u)
    rw [encode_binaryValue u] at hlast
    rw [hp] at hlast
    by_contra hne
    have h1 : binaryValue u % 2 = 1 := by omega
    rw [h1] at hlast; cases hlast
  have he : binaryValue u = 2 * (binaryValue u / 2) := by omega
  conv_lhs => rw [← encode_binaryValue u, he]
  rfl

theorem gameSigns_graph_eq (r q₁ q₂ a₁ a₂ : Nat) :
    (gameSigns r q₁ q₂ a₁ a₂).graph =
      ClockedLayout.graph (c := r + 1) (f := 1 + (q₁ + q₂)) (a := 2 * a₁ + 2 * a₂)
        (gameGuardProp q₁ q₂ a₁ a₂) := by
  let c := r + 1; let f := 1 + (q₁ + q₂); let a := 2 * a₁ + 2 * a₂
  have hpos : ∀ (i : Fin (c + (f + a))) (j : Fin i.val),
      (gameSigns r q₁ q₂ a₁ a₂).positive i j = true ↔
        ∃ (x : Fin a) (y : Fin f), i = replySlot c f x ∧ j.val = (featureSlot c a y).val ∧
          gameGuardProp q₁ q₂ a₁ a₂ x y := by
    intro i j; unfold gameSigns gameGuardProp; dsimp only
    constructor
    · intro h
      split_ifs at h with hi hj
      · refine ⟨⟨i.val - (c + f), by have := i.isLt; dsimp only [c, f, gameQueryCount] at *; omega⟩, ⟨j.val - c, by omega⟩, ?_, ?_, h⟩
        · apply Fin.ext; change i.val = c + (f + (i.val - (c + f))); omega
        · change j.val = c + (j.val - c); omega
    · rintro ⟨x, y, rfl, hjv, hg⟩
      have hi : c + f ≤ (replySlot c f x).val := by change c + f ≤ c + (f + x.val); omega
      have hj : c ≤ j.val ∧ j.val < c + f := by change j.val = c + y.val at hjv; omega
      simp only [c, f] at hi hj ⊢
      rw [dite_eq_left hi, dite_eq_left hj]
      have hx : (⟨(replySlot c f x).val - (c + f), by omega⟩ : Fin a) = x :=
        Fin.ext (by change c + (f + x.val) - (c + f) = x.val; omega)
      have hy : (⟨j.val - c, by omega⟩ : Fin f) = y :=
        Fin.ext (by change j.val - c = y.val; change j.val = c + y.val at hjv; omega)
      rw [show (⟨(replySlot c f x).val - (r + 1 + (1 + (q₁ + q₂))), _⟩ : Fin (2 * a₁ + 2 * a₂)) = x from hx,
          show (⟨j.val - (r + 1), _⟩ : Fin (1 + (q₁ + q₂))) = y from hy]
      exact hg
  have hneg : ∀ (i : Fin (c + (f + a))) (j : Fin i.val),
      (gameSigns r q₁ q₂ a₁ a₂).negative i j = true ↔
        j.val < c ∧ i.val < c + f ∨
          ∃ (x : Fin a) (y : Fin f), i = replySlot c f x ∧ j.val = (featureSlot c a y).val ∧
            gameGuardProp q₁ q₂ a₁ a₂ x y := by
    intro i j; rw [← hpos i j]; unfold gameSigns; dsimp only [c, f]
    by_cases hlt : j.val < r + 1 ∧ i.val < r + 1 + (1 + (q₁ + q₂))
    · simp [hlt.1, hlt.2]
    · simp
  dsimp only [CertificateVerifier.Signs.graph, ClockedLayout.graph]
  congr 1 <;> (funext i j; exact propext (by first | exact hpos i j | exact hneg i j))

private theorem gameOutputFormula_eval {r q₁ q₂ a₁ a₂ tot : Nat}
    (hdim : gameQueryCount r q₁ q₂ a₁ a₂ ≤ tot)
    (qw1 : Fin q₁ → Fin tot) (qw2 : Fin q₂ → Fin tot) (aw : Fin tot)
    (val : Transcript tot) (x : Transcript (gameQueryCount r q₁ q₂ a₁ a₂))
    (Γ : SuccinctTwoProverGame) (hr : Γ.r = r) (hq1 : Γ.q₁ = q₁) (hq2 : Γ.q₂ = q₂)
    (ha1 : Γ.a₁ = a₁) (ha2 : Γ.a₂ = a₂)
    (hin : ∀ k : Fin (gameQueryCount r q₁ q₂ a₁ a₂), val ⟨k.val, k.isLt.trans_le hdim⟩ = x k)
    (h1 : ∀ i : Fin Γ.q₁, val (qw1 ⟨i.val, hq1 ▸ i.isLt⟩) =
      (Γ.question₁ i).eval (fun k => x ⟨k.val, by dsimp [gameQueryCount]; omega⟩))
    (h2 : ∀ j : Fin Γ.q₂, val (qw2 ⟨j.val, hq2 ▸ j.isLt⟩) =
      (Γ.question₂ j).eval (fun k => x ⟨k.val, by dsimp [gameQueryCount]; omega⟩))
    (hacc : val aw = Γ.accept.eval (join3
      (fun k => x ⟨k.val, by dsimp [gameQueryCount]; omega⟩)
      (fun i => x ⟨(r + 1) + (1 + (q₁ + q₂)) + 2 * i.val, by dsimp [gameQueryCount]; omega⟩)
      (fun j => x ⟨(r + 1) + (1 + (q₁ + q₂)) + 2 * a₁ + 2 * j.val, by dsimp [gameQueryCount]; omega⟩))) :
    let c := r + 1; let f := 1 + (q₁ + q₂)
    (gameOutputFormula r q₁ q₂ a₁ a₂ tot hdim qw1 qw2 aw).eval val = true ↔
      x ⟨r, by dsimp [gameQueryCount]; omega⟩ = false ∧
      x ⟨c, by dsimp [c, gameQueryCount]; omega⟩ = true ∧
      (∀ i : Fin Γ.q₁, x ⟨c + 1 + i.val, by dsimp [c, gameQueryCount]; omega⟩ =
        (Γ.question₁ i).eval (fun k => x ⟨k.val, by dsimp [gameQueryCount]; omega⟩)) ∧
      (∀ j : Fin Γ.q₂, x ⟨c + 1 + q₁ + j.val, by dsimp [c, gameQueryCount]; omega⟩ =
        (Γ.question₂ j).eval (fun k => x ⟨k.val, by dsimp [gameQueryCount]; omega⟩)) ∧
      (∀ i : Fin a₁, x ⟨c + f + 2 * i.val + 1, by dsimp [c, f, gameQueryCount]; omega⟩ =
        !x ⟨c + f + 2 * i.val, by dsimp [c, f, gameQueryCount]; omega⟩) ∧
      (∀ j : Fin a₂, x ⟨c + f + 2 * a₁ + 2 * j.val + 1, by dsimp [c, f, gameQueryCount]; omega⟩ =
        !x ⟨c + f + 2 * a₁ + 2 * j.val, by dsimp [c, f, gameQueryCount]; omega⟩) ∧
      Γ.accept.eval (join3
        (fun k => x ⟨k.val, by dsimp [gameQueryCount]; omega⟩)
        (fun i => x ⟨c + f + 2 * i.val, by dsimp [c, f, gameQueryCount]; omega⟩)
        (fun j => x ⟨c + f + 2 * a₁ + 2 * j.val, by dsimp [c, f, gameQueryCount]; omega⟩)) = true := by
  subst hr hq1 hq2 ha1 ha2
  dsimp only [gameOutputFormula]
  have hxor : ∀ a b : Bool, (UnboundedFormula.xor (.literal a : UnboundedFormula Empty) (.literal b)).eval Empty.elim = true ↔ b = !a := by
    intro a b; cases a <;> cases b <;> decide
  have hxr : ∀ u v : Fin tot, (UnboundedFormula.xor (.input u) (.input v)).eval val = true ↔ val v = !val u := by
    intro u v; simp only [UnboundedFormula.xor, UnboundedFormula.eval_either, UnboundedFormula.eval_both,
      UnboundedFormula.eval_neg, UnboundedFormula.eval_input]
    cases val u <;> cases val v <;> decide
  have hag : ∀ u v : Fin tot, (UnboundedFormula.agree (.input u) (.input v)).eval val = true ↔ val u = val v := by
    intro u v; simp [UnboundedFormula.eval_agree]
  simp only [UnboundedFormula.eval_both, UnboundedFormula.eval_neg, UnboundedFormula.eval_all,
    UnboundedFormula.eval_input, Bool.and_eq_true, Bool.not_eq_true', hag, hxr, h1, h2, hacc]
  have e0 : val ⟨Γ.r, by dsimp [gameQueryCount] at hdim; omega⟩ = x ⟨Γ.r, by dsimp [gameQueryCount]; omega⟩ :=
    hin ⟨Γ.r, by dsimp [gameQueryCount]; omega⟩
  have e1 : val ⟨Γ.r + 1, by dsimp [gameQueryCount] at hdim; omega⟩ = x ⟨Γ.r + 1, by dsimp [gameQueryCount]; omega⟩ :=
    hin ⟨Γ.r + 1, by dsimp [gameQueryCount]; omega⟩
  have eq1 : ∀ i : Fin Γ.q₁, val ⟨Γ.r + 1 + 1 + i.val, by dsimp [gameQueryCount] at hdim; omega⟩ =
      x ⟨Γ.r + 1 + 1 + i.val, by dsimp [gameQueryCount]; omega⟩ :=
    fun i => hin ⟨Γ.r + 1 + 1 + i.val, by dsimp [gameQueryCount]; omega⟩
  have eq2 : ∀ j : Fin Γ.q₂, val ⟨Γ.r + 1 + 1 + Γ.q₁ + j.val, by dsimp [gameQueryCount] at hdim; omega⟩ =
      x ⟨Γ.r + 1 + 1 + Γ.q₁ + j.val, by dsimp [gameQueryCount]; omega⟩ :=
    fun j => hin ⟨Γ.r + 1 + 1 + Γ.q₁ + j.val, by dsimp [gameQueryCount]; omega⟩
  have er1a : ∀ i : Fin Γ.a₁, val ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * i.val, by dsimp [gameQueryCount] at hdim; omega⟩ =
      x ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * i.val, by dsimp [gameQueryCount]; omega⟩ :=
    fun i => hin ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * i.val, by dsimp [gameQueryCount]; omega⟩
  have er1b : ∀ i : Fin Γ.a₁, val ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * i.val + 1, by dsimp [gameQueryCount] at hdim; omega⟩ =
      x ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * i.val + 1, by dsimp [gameQueryCount]; omega⟩ :=
    fun i => hin ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * i.val + 1, by dsimp [gameQueryCount]; omega⟩
  have er2a : ∀ j : Fin Γ.a₂, val ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * Γ.a₁ + 2 * j.val, by dsimp [gameQueryCount] at hdim; omega⟩ =
      x ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * Γ.a₁ + 2 * j.val, by dsimp [gameQueryCount]; omega⟩ :=
    fun j => hin ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * Γ.a₁ + 2 * j.val, by dsimp [gameQueryCount]; omega⟩
  have er2b : ∀ j : Fin Γ.a₂, val ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * Γ.a₁ + 2 * j.val + 1, by dsimp [gameQueryCount] at hdim; omega⟩ =
      x ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * Γ.a₁ + 2 * j.val + 1, by dsimp [gameQueryCount]; omega⟩ :=
    fun j => hin ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * Γ.a₁ + 2 * j.val + 1, by dsimp [gameQueryCount]; omega⟩
  simp only [e0, e1, eq1, eq2, er1a, er1b, er2a, er2b]
  tauto

theorem gameOutputCircuit_eval (Γ : SuccinctTwoProverGame)
    (x : Transcript (gameQueryCount Γ.r Γ.q₁ Γ.q₂ Γ.a₁ Γ.a₂)) :
    let c := Γ.r + 1; let f := 1 + (Γ.q₁ + Γ.q₂)
    (gameOutputCircuit Γ).eval x = true ↔
      x ⟨Γ.r, by dsimp [gameQueryCount]; omega⟩ = false ∧
      x ⟨c, by dsimp [c, gameQueryCount]; omega⟩ = true ∧
      (∀ i : Fin Γ.q₁, x ⟨c + 1 + i.val, by dsimp [c, gameQueryCount]; omega⟩ =
        (Γ.question₁ i).eval (fun k => x ⟨k.val, by dsimp [gameQueryCount]; omega⟩)) ∧
      (∀ j : Fin Γ.q₂, x ⟨c + 1 + Γ.q₁ + j.val, by dsimp [c, gameQueryCount]; omega⟩ =
        (Γ.question₂ j).eval (fun k => x ⟨k.val, by dsimp [gameQueryCount]; omega⟩)) ∧
      (∀ i : Fin Γ.a₁, x ⟨c + f + 2 * i.val + 1, by dsimp [c, f, gameQueryCount]; omega⟩ =
        !x ⟨c + f + 2 * i.val, by dsimp [c, f, gameQueryCount]; omega⟩) ∧
      (∀ j : Fin Γ.a₂, x ⟨c + f + 2 * Γ.a₁ + 2 * j.val + 1, by dsimp [c, f, gameQueryCount]; omega⟩ =
        !x ⟨c + f + 2 * Γ.a₁ + 2 * j.val, by dsimp [c, f, gameQueryCount]; omega⟩) ∧
      Γ.accept.eval (join3
        (fun k => x ⟨k.val, by dsimp [gameQueryCount]; omega⟩)
        (fun i => x ⟨c + f + 2 * i.val, by dsimp [c, f, gameQueryCount]; omega⟩)
        (fun j => x ⟨c + f + 2 * Γ.a₁ + 2 * j.val, by dsimp [c, f, gameQueryCount]; omega⟩)) = true := by
  let n := gameQueryCount Γ.r Γ.q₁ Γ.q₂ Γ.a₁ Γ.a₂
  let c := Γ.r + 1; let f := 1 + (Γ.q₁ + Γ.q₂)
  let B0 := CircuitBody.empty n
  let argQ1 : Fin Γ.q₁ → Fin Γ.r → Fin (n + B0.gateCount) :=
    fun _ k => ⟨k.val, by dsimp [B0, n, gameQueryCount, CircuitBody.empty]; omega⟩
  let B1 := B0.embedFamily Γ.question₁ argQ1
  let argQ2 : Fin Γ.q₂ → Fin Γ.r → Fin (n + B1.gateCount) :=
    fun _ k => ⟨k.val, by dsimp [n, gameQueryCount]; omega⟩
  let B2 := B1.embedFamily Γ.question₂ argQ2
  let argAcc : Fin (Γ.r + Γ.a₁ + Γ.a₂) → Fin (n + B2.gateCount) := fun k =>
    ⟨if k.val < Γ.r then k.val
     else if k.val < Γ.r + Γ.a₁ then c + f + 2 * (k.val - Γ.r)
     else c + f + 2 * Γ.a₁ + 2 * (k.val - (Γ.r + Γ.a₁)),
      by dsimp [n, c, f, gameQueryCount]; split <;> [omega; split <;> omega]⟩
  let B3 := B2.embed Γ.accept argAcc
  have h1o : ∀ k hk hk0, B1.evalAll x ⟨k, hk⟩ = B0.evalAll x ⟨k, hk0⟩ := fun k hk hk0 =>
    B0.embedFamily_eval_old Γ.question₁ argQ1 x ⟨k, hk0⟩
  have h2o : ∀ k hk hk1, B2.evalAll x ⟨k, hk⟩ = B1.evalAll x ⟨k, hk1⟩ := fun k hk hk1 =>
    B1.embedFamily_eval_old Γ.question₂ argQ2 x ⟨k, hk1⟩
  have h3o : ∀ k hk hk2, B3.evalAll x ⟨k, hk⟩ = B2.evalAll x ⟨k, hk2⟩ := fun k hk hk2 =>
    B2.embed_eval_old Γ.accept argAcc x ⟨k, hk2⟩
  have h01 : B0.gateCount ≤ B1.gateCount := by
    have := B0.embedFamily_gateCount Γ.question₁ argQ1; dsimp [B1]; omega
  have h12 : B1.gateCount ≤ B2.gateCount := by
    have := B1.embedFamily_gateCount Γ.question₂ argQ2; dsimp [B2]; omega
  unfold gameOutputCircuit; dsimp only
  rw [CircuitBody.finish_eval, CircuitBody.push_eval_last]
  refine gameOutputFormula_eval _ _ _ _ (B3.evalAll x) x Γ rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · intro k
    exact (h3o k.val _ (by have := k.isLt; omega)).trans
      ((h2o k.val _ (by have := k.isLt; omega)).trans (h1o k.val _ k.isLt))
  · intro i
    let w := B0.embedFamilyOut Γ.question₁ argQ1 i
    exact (h3o w.val _ (by have := w.isLt; dsimp [B1] at *; omega)).trans
      ((h2o w.val _ w.isLt).trans (B0.embedFamily_eval_out Γ.question₁ argQ1 x i))
  · intro j
    let w := B1.embedFamilyOut Γ.question₂ argQ2 j
    refine (h3o w.val _ w.isLt).trans ((B1.embedFamily_eval_out Γ.question₂ argQ2 x j).trans ?_)
    congr 1; funext k; exact h1o k.val _ (by dsimp [n, gameQueryCount]; omega)
  · rw [B2.embed_eval_out Γ.accept argAcc x]
    congr 1; funext k
    have hk := (h2o (argAcc k).val (argAcc k).isLt (by
      dsimp [argAcc, n, c, f, gameQueryCount]; split <;> [omega; split <;> omega])).trans
      (h1o (argAcc k).val _ (by
        dsimp [argAcc, n, c, f, gameQueryCount]; split <;> [omega; split <;> omega]))
    rw [hk]; dsimp only [B0, CircuitBody.empty_evalAll, join3]
    by_cases h1 : k.val < Γ.r
    · simp only [h1, dite_true]; exact congrArg x (Fin.ext (by simp [argAcc, h1]))
    · by_cases h2 : k.val < Γ.r + Γ.a₁
      · simp only [h1, h2, dite_false, dite_true]; exact congrArg x (Fin.ext (by simp [argAcc, h1, h2, c, f]))
      · simp only [h1, h2, dite_false]; exact congrArg x (Fin.ext (by simp [argAcc, h1, h2, c, f]))

private def encodeConcrete (Γ : SuccinctTwoProverGame) (rec : GameDAG.GameRecord Γ.r Γ.a₁ Γ.a₂) :
    ClockedLayout.Trace (Γ.r + 1) (1 + (Γ.q₁ + Γ.q₂)) (2 * Γ.a₁ + 2 * Γ.a₂) :=
  ClockedLayout.assemble (GameDAG.clockCode rec.tape false)
    (fun j =>
      if h0 : j.val = 0 then true
      else if hj : j.val < 1 + Γ.q₁ then Γ.toGame.question₁ rec.tape ⟨j.val - 1, by have := j.isLt; omega⟩
      else Γ.toGame.question₂ rec.tape ⟨j.val - (1 + Γ.q₁), by have := j.isLt; omega⟩)
    (fun i =>
      if hi : i.val < 2 * Γ.a₁ then
        let b := rec.reply₁ ⟨i.val / 2, by omega⟩
        if i.val % 2 = 0 then b else !b
      else
        let b := rec.reply₂ ⟨(i.val - 2 * Γ.a₁) / 2, by omega⟩
        if (i.val - 2 * Γ.a₁) % 2 = 0 then b else !b)

private def sepConcrete (Γ : SuccinctTwoProverGame) (tape : Fin (2 ^ Γ.r)) :
    ClockedLayout.Trace (Γ.r + 1) (1 + (Γ.q₁ + Γ.q₂)) (2 * Γ.a₁ + 2 * Γ.a₂) :=
  ClockedLayout.assemble (GameDAG.clockCode tape true) (fun _ => false) (fun _ => false)

private def parseConcrete (Γ : SuccinctTwoProverGame)
    (x : Transcript (gameQueryCount Γ.r Γ.q₁ Γ.q₂ Γ.a₁ Γ.a₂)) :
    GameDAG.GameRecord Γ.r Γ.a₁ Γ.a₂ where
  tape := ⟨binaryValue (clock x) / 2, by
    have h := binary_bound (clock x); rw [Nat.pow_succ] at h; omega⟩
  reply₁ i := replies x ⟨2 * i.val, by omega⟩
  reply₂ j := replies x ⟨2 * Γ.a₁ + 2 * j.val, by omega⟩

private theorem eval_true_eq_encodeConcrete (Γ : SuccinctTwoProverGame)
    (x : Transcript (gameQueryCount Γ.r Γ.q₁ Γ.q₂ Γ.a₁ Γ.a₂))
    (hx : (gameOutputCircuit Γ).eval x = true) :
    Γ.toGame.AcceptedRecord (parseConcrete Γ x) ∧ x = encodeConcrete Γ (parseConcrete Γ x) := by
  obtain ⟨hp, ha, hq1, hq2, hr1, hr2, hacc⟩ := (gameOutputCircuit_eval Γ x).mp hx
  have hclk : clock x = GameDAG.clockCode (parseConcrete Γ x).tape false :=
    clockCode_of_phase_false (clock x) hp
  have htbits : (fun k : Fin Γ.r => x ⟨k.val, by dsimp [gameQueryCount]; omega⟩) =
      binaryTranscript Γ.r (parseConcrete Γ x).tape.val := by
    funext k
    have h1 := congrFun hclk ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    have h2 : clock x ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = x ⟨k.val, by dsimp [gameQueryCount]; omega⟩ := rfl
    rw [h2] at h1; rw [h1]
    exact binaryTranscript_init _ k
  refine ⟨?_, ?_⟩
  · change Γ.accept.eval (join3 (binaryTranscript Γ.r (parseConcrete Γ x).tape.val)
      (parseConcrete Γ x).reply₁ (parseConcrete Γ x).reply₂) = true
    rw [← htbits]
    have h1 : (parseConcrete Γ x).reply₁ = fun i => x ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * i.val, by dsimp [gameQueryCount]; omega⟩ := by
      funext i; exact congrArg x (Fin.ext (by simp; omega))
    have h2 : (parseConcrete Γ x).reply₂ = fun j => x ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * Γ.a₁ + 2 * j.val, by dsimp [gameQueryCount]; omega⟩ := by
      funext j; exact congrArg x (Fin.ext (by simp; omega))
    rw [h1, h2]; exact hacc
  · funext m
    let c := Γ.r + 1; let f := 1 + (Γ.q₁ + Γ.q₂)
    by_cases h1 : m.val < c
    · have hm := congrFun hclk ⟨m.val, h1⟩
      have hl : clock x ⟨m.val, h1⟩ = x m := rfl
      have hr : clock (encodeConcrete Γ (parseConcrete Γ x)) ⟨m.val, h1⟩ =
          encodeConcrete Γ (parseConcrete Γ x) m := rfl
      rw [← hl, ← hr, encodeConcrete, clock_assemble]; exact hm
    · by_cases h2 : m.val < c + f
      · let j : Fin f := ⟨m.val - c, by omega⟩
        have hl : features x j = x m := congrArg x (Fin.ext (by change c + (m.val - c) = m.val; omega))
        have hr : features (encodeConcrete Γ (parseConcrete Γ x)) j = encodeConcrete Γ (parseConcrete Γ x) m :=
          congrArg (encodeConcrete Γ (parseConcrete Γ x)) (Fin.ext (by change c + (m.val - c) = m.val; omega))
        rw [← hl, ← hr, encodeConcrete, features_assemble]; dsimp only [j]
        by_cases hj0 : m.val - c = 0
        · simp only [hj0, ↓reduceDIte]
          exact ha
        · by_cases hj1 : m.val - c < 1 + Γ.q₁
          · simp only [hj0, hj1, ↓reduceDIte, SuccinctTwoProverGame.toGame, ← htbits]
            have := hq1 ⟨m.val - c - 1, by omega⟩
            exact (congrArg x (Fin.ext (by change c + (m.val - c) = c + 1 + (m.val - c - 1); omega))).trans this
          · simp only [hj0, hj1, ↓reduceDIte, SuccinctTwoProverGame.toGame, ← htbits]
            have := hq2 ⟨m.val - c - (1 + Γ.q₁), by omega⟩
            exact (congrArg x (Fin.ext (by change c + (m.val - c) = c + 1 + Γ.q₁ + (m.val - c - (1 + Γ.q₁)); omega))).trans this
      · let i : Fin (2 * Γ.a₁ + 2 * Γ.a₂) := ⟨m.val - (c + f), by have := m.isLt; dsimp only [c, f, gameQueryCount] at *; omega⟩
        have hl : replies x i = x m := congrArg x (Fin.ext (by change c + (f + (m.val - (c + f))) = m.val; omega))
        have hr : replies (encodeConcrete Γ (parseConcrete Γ x)) i = encodeConcrete Γ (parseConcrete Γ x) m :=
          congrArg (encodeConcrete Γ (parseConcrete Γ x)) (Fin.ext (by change c + (f + (m.val - (c + f))) = m.val; omega))
        rw [← hl, ← hr, encodeConcrete, replies_assemble]; dsimp only [i]
        by_cases hi1 : m.val - (c + f) < 2 * Γ.a₁
        · simp only [hi1, ↓reduceDIte, parseConcrete]
          let idx : Fin Γ.a₁ := ⟨(m.val - (c + f)) / 2, by omega⟩
          by_cases hev : (m.val - (c + f)) % 2 = 0
          · simp only [hev, ↓reduceIte]
            exact congrArg x (Fin.ext (by simp; omega))
          · simp only [hev, ↓reduceIte]
            have h1 := hr1 idx
            have heq : replies x ⟨m.val - (c + f), by have := m.isLt; dsimp only [c, f, gameQueryCount] at *; omega⟩ =
                x ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * idx.val + 1, by dsimp [gameQueryCount]; omega⟩ :=
              congrArg x (Fin.ext (by simp [idx, c, f]; omega))
            have heq2 : replies x ⟨2 * idx.val, by omega⟩ =
                x ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * idx.val, by dsimp [gameQueryCount]; omega⟩ :=
              congrArg x (Fin.ext (by simp [idx, c, f]; omega))
            rw [heq, heq2]; exact h1
        · simp only [hi1, ↓reduceDIte, parseConcrete]
          let idx : Fin Γ.a₂ := ⟨(m.val - (c + f) - 2 * Γ.a₁) / 2, by have := i.isLt; dsimp only [i] at this; omega⟩
          by_cases hev : (m.val - (c + f) - 2 * Γ.a₁) % 2 = 0
          · simp only [hev, ↓reduceIte]
            exact congrArg x (Fin.ext (by simp; omega))
          · simp only [hev, ↓reduceIte]
            have h2 := hr2 idx
            have heq : replies x ⟨m.val - (c + f), by have := m.isLt; dsimp only [c, f, gameQueryCount] at *; omega⟩ =
                x ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * Γ.a₁ + 2 * idx.val + 1, by dsimp [gameQueryCount]; omega⟩ :=
              congrArg x (Fin.ext (by simp [idx, c, f]; omega))
            have heq2 : replies x ⟨2 * Γ.a₁ + 2 * idx.val, by omega⟩ =
                x ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * Γ.a₁ + 2 * idx.val, by dsimp [gameQueryCount]; omega⟩ :=
              congrArg x (Fin.ext (by simp [idx, c, f]; omega))
            rw [heq, heq2]; exact h2

private theorem encodeConcrete_eval_true (Γ : SuccinctTwoProverGame)
    (rec : GameDAG.GameRecord Γ.r Γ.a₁ Γ.a₂) (ha : Γ.toGame.AcceptedRecord rec) :
    (gameOutputCircuit Γ).eval (encodeConcrete Γ rec) = true := by
  let e := encodeConcrete Γ rec
  let c := Γ.r + 1; let f := 1 + (Γ.q₁ + Γ.q₂)
  have hclk : clock e = GameDAG.clockCode rec.tape false := clock_assemble _ _ _
  have htbits : (fun k : Fin Γ.r => e ⟨k.val, by omega⟩) =
      binaryTranscript Γ.r rec.tape.val := by
    funext k
    have h1 := congrFun hclk ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    exact h1.trans (binaryTranscript_init _ k)
  have hfeat : ∀ (k : Fin f) (hk : c + k.val < gameQueryCount Γ.r Γ.q₁ Γ.q₂ Γ.a₁ Γ.a₂),
      e ⟨c + k.val, hk⟩ = features e k := fun k _ => congrArg e (Fin.ext (by simp [c]))
  have hrep : ∀ (k : Fin (2 * Γ.a₁ + 2 * Γ.a₂)) (hk : c + f + k.val < gameQueryCount Γ.r Γ.q₁ Γ.q₂ Γ.a₁ Γ.a₂),
      e ⟨c + f + k.val, hk⟩ = replies e k := fun k _ => congrArg e (Fin.ext (by simp [c, f]; omega))
  refine (gameOutputCircuit_eval Γ e).mpr ⟨congrFun hclk (Fin.last Γ.r) |>.trans (clockCode_last rec.tape false), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hfeat ⟨0, by omega⟩ (by dsimp [c, gameQueryCount]; omega)
    rw [show e ⟨Γ.r + 1, _⟩ = features e ⟨0, by omega⟩ from this]; simp [e, encodeConcrete]
  · intro i
    have hl : e ⟨Γ.r + 1 + 1 + i.val, by omega⟩ = features e ⟨1 + i.val, by omega⟩ :=
      congrArg e (Fin.ext (by simp; omega))
    rw [hl, show features e ⟨1 + i.val, by omega⟩ = Γ.toGame.question₁ rec.tape i from by
      simp [e, encodeConcrete, show 1 + i.val < 1 + Γ.q₁ by omega]]
    simp [SuccinctTwoProverGame.toGame, htbits]
  · intro j
    have hl : e ⟨Γ.r + 1 + 1 + Γ.q₁ + j.val, by omega⟩ =
        features e ⟨1 + Γ.q₁ + j.val, by omega⟩ :=
      congrArg e (Fin.ext (by simp; omega))
    rw [hl, show features e ⟨1 + Γ.q₁ + j.val, by omega⟩ = Γ.toGame.question₂ rec.tape j from by
      simp [e, encodeConcrete, show ¬ 1 + Γ.q₁ + j.val < 1 + Γ.q₁ by omega]]
    simp [SuccinctTwoProverGame.toGame, htbits]
  · intro i
    have h0 : e ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * i.val, by omega⟩ = rec.reply₁ i :=
      (congrArg e (Fin.ext (by simp [c, f]))).trans
        ((hrep ⟨2 * i.val, by omega⟩ (by dsimp [c, f, gameQueryCount]; omega)).trans (by
          simp [e, encodeConcrete, show 2 * i.val < 2 * Γ.a₁ by omega]))
    have h1 : e ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * i.val + 1, by omega⟩ = !rec.reply₁ i :=
      (congrArg e (Fin.ext (by simp [c, f]; omega))).trans
        ((hrep ⟨2 * i.val + 1, by omega⟩ (by dsimp [c, f, gameQueryCount]; omega)).trans (by
          simp [e, encodeConcrete, show 2 * i.val + 1 < 2 * Γ.a₁ by omega,
            show (2 * i.val + 1) / 2 = i.val by omega, show (2 * i.val + 1) % 2 = 1 by omega]))
    rw [h0, h1]
  · intro j
    have h0 : e ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * Γ.a₁ + 2 * j.val, by omega⟩ = rec.reply₂ j :=
      (congrArg e (Fin.ext (by simp [c, f]; omega))).trans
        ((hrep ⟨2 * Γ.a₁ + 2 * j.val, by omega⟩ (by dsimp [c, f, gameQueryCount]; omega)).trans (by
          simp [e, encodeConcrete, show ¬ 2 * Γ.a₁ + 2 * j.val < 2 * Γ.a₁ by omega]))
    have h1 : e ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * Γ.a₁ + 2 * j.val + 1, by omega⟩ = !rec.reply₂ j :=
      (congrArg e (Fin.ext (by simp [c, f]; omega))).trans
        ((hrep ⟨2 * Γ.a₁ + 2 * j.val + 1, by omega⟩ (by dsimp [c, f, gameQueryCount]; omega)).trans (by
          simp [e, encodeConcrete, show ¬ 2 * Γ.a₁ + 2 * j.val + 1 < 2 * Γ.a₁ by omega,
            show (2 * Γ.a₁ + 2 * j.val + 1 - 2 * Γ.a₁) / 2 = j.val by omega,
            show (2 * Γ.a₁ + 2 * j.val + 1 - 2 * Γ.a₁) % 2 = 1 by omega]))
    rw [h0, h1]
  · have hr1 : (fun i : Fin Γ.a₁ => e ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * i.val, by omega⟩) = rec.reply₁ := by
      funext i
      exact (congrArg e (Fin.ext (by simp [c, f]))).trans
        ((hrep ⟨2 * i.val, by omega⟩ (by dsimp [c, f, gameQueryCount]; omega)).trans (by
          simp [e, encodeConcrete, show 2 * i.val < 2 * Γ.a₁ by omega]))
    have hr2 : (fun j : Fin Γ.a₂ => e ⟨Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * Γ.a₁ + 2 * j.val, by omega⟩) = rec.reply₂ := by
      funext j
      exact (congrArg e (Fin.ext (by simp [c, f]; omega :
          Γ.r + 1 + (1 + (Γ.q₁ + Γ.q₂)) + 2 * Γ.a₁ + 2 * j.val = c + f + (2 * Γ.a₁ + 2 * j.val)))).trans
        ((hrep ⟨2 * Γ.a₁ + 2 * j.val, by omega⟩ (by dsimp [c, f, gameQueryCount]; omega)).trans (by
          simp [e, encodeConcrete, show ¬ 2 * Γ.a₁ + 2 * j.val < 2 * Γ.a₁ by omega]))
    rw [htbits, hr1, hr2]; exact ha

private theorem clock_lt_implies_binary_lt {c f a : Nat} {x y : Trace c f a}
    (h : binaryValue (clock x) < binaryValue (clock y)) : binaryValue x < binaryValue y := by
  have hne : clock x ≠ clock y := fun he => Nat.ne_of_lt h (congrArg binaryValue he)
  obtain ⟨p, hdiff, hpre⟩ := first_disagreement hne
  cases hx : clock x p <;> cases hy : clock y p
  · exact absurd (hx.trans hy.symm) hdiff
  · exact binary_rises (i := clockSlot a f p) hx hy (funext fun j => congrFun hpre ⟨j.val, j.isLt⟩)
  · have := binary_rises hy hx hpre.symm; omega
  · exact absurd (hx.trans hy.symm) hdiff

def compileGameToRank_encoding (Γ : SuccinctTwoProverGame) (K : Nat) :
    GameRankEncoding (compileGameToRank Γ K).signs.graph
      (compileGameToRank Γ K).outputCircuit.eval Γ.toGame := by
  let paired (rec : GameDAG.GameRecord Γ.r Γ.a₁ Γ.a₂) (p : Bool) :=
    if p then sepConcrete Γ rec.tape else encodeConcrete Γ rec
  have hpclk : ∀ rec p, binaryValue (clock (paired rec p)) = 2 * rec.tape.val + if p then 1 else 0 := by
    intro rec p; cases p <;> simp [paired, sepConcrete, encodeConcrete, clockCode_value]
  have hcompat_p : ∀ x y p q,
      binaryValue (clock (paired x p)) < binaryValue (clock (paired y q)) →
      (p = false → q = false → Γ.toGame.ReplyConsistent x y) →
      Compatible (gameSigns Γ.r Γ.q₁ Γ.q₂ Γ.a₁ Γ.a₂).graph (paired x p) (paired y q) := by
    intro x y p q hlt hrc
    rw [gameSigns_graph_eq, ClockedLayout.compatible_iff]
    refine ⟨hlt.le, fun he => absurd (congrArg binaryValue he) (Nat.ne_of_lt hlt), fun i hg hi => ?_⟩
    cases p with
    | true => simp [paired, sepConcrete] at hi
    | false =>
      cases q with
      | true =>
        have hb := hg ⟨0, by omega⟩ (by simp [gameGuardProp, gameGuardBool])
        simp [paired, encodeConcrete, sepConcrete] at hb
      | false =>
        have hc := hrc rfl rfl
        simp only [paired, Bool.false_eq_true, ↓reduceIte, encodeConcrete, replies_assemble] at hi ⊢
        by_cases h1 : i.val < 2 * Γ.a₁
        · simp only [h1, ↓reduceDIte] at hi ⊢
          have hq : Γ.toGame.question₁ x.tape = Γ.toGame.question₁ y.tape := by
            funext j
            have hj := hg ⟨1 + j.val, by omega⟩ (by simp [gameGuardProp, gameGuardBool, h1])
            simp [paired, encodeConcrete] at hj; exact hj
          rw [← hc.1 hq]; exact hi
        · simp only [h1, ↓reduceDIte] at hi ⊢
          have hq : Γ.toGame.question₂ x.tape = Γ.toGame.question₂ y.tape := by
            funext j
            have hj := hg ⟨1 + Γ.q₁ + j.val, by omega⟩ (by
              simp [gameGuardProp, gameGuardBool, h1])
            simp [paired, encodeConcrete, show ¬ 1 + Γ.q₁ + j.val < 1 + Γ.q₁ by omega] at hj; exact hj
          rw [← hc.2 hq]; exact hi
  have hbot : (gameOutputCircuit Γ).eval (zeroTranscript _) = false := by
    cases h : (gameOutputCircuit Γ).eval (zeroTranscript _)
    · rfl
    · have := ((gameOutputCircuit_eval Γ _).mp h).2.1; simp [zeroTranscript] at this
  have htop : (gameOutputCircuit Γ).eval (run (topSystem _)) = false := by
    cases h : (gameOutputCircuit Γ).eval (run (topSystem _))
    · rfl
    · have := ((gameOutputCircuit_eval Γ _).mp h).1; rw [run_topSystem] at this; cases this
  have hsep : ∀ t, (gameOutputCircuit Γ).eval (sepConcrete Γ t) = false := by
    intro t; cases h : (gameOutputCircuit Γ).eval (sepConcrete Γ t)
    · rfl
    · have := ((gameOutputCircuit_eval Γ _).mp h).2.1
      have : features (sepConcrete Γ t) ⟨0, by omega⟩ = true := this
      simp [sepConcrete] at this
  refine
    { bottom_zero := hbot
      top_zero := htop
      readRecord := parseConcrete Γ
      recordAccepted := fun x hx => (eval_true_eq_encodeConcrete Γ x hx).1
      recordsOrdered := fun x y hx hy hcomp hne => ?_
      block := paired
      blockLegal := fun rec ha => ?_
      blocksOrdered := fun x y _ _ hlt hrc => ?_ }
  · let x' : Trace (Γ.r + 1) (1 + (Γ.q₁ + Γ.q₂)) (2 * Γ.a₁ + 2 * Γ.a₂) := x
    let y' : Trace (Γ.r + 1) (1 + (Γ.q₁ + Γ.q₂)) (2 * Γ.a₁ + 2 * Γ.a₂) := y
    obtain ⟨_, hxe⟩ := eval_true_eq_encodeConcrete Γ x' hx
    obtain ⟨_, hye⟩ := eval_true_eq_encodeConcrete Γ y' hy
    have hcomp' : Compatible (gameSigns Γ.r Γ.q₁ Γ.q₂ Γ.a₁ Γ.a₂).graph x' y' := hcomp
    rw [gameSigns_graph_eq] at hcomp'
    obtain ⟨hc, _, hr⟩ := (ClockedLayout.compatible_iff _ x' y').mp hcomp'
    let rx := parseConcrete Γ x'; let ry := parseConcrete Γ y'
    have hxe' : x' = encodeConcrete Γ rx := hxe
    have hye' : y' = encodeConcrete Γ ry := hye
    have hxc : binaryValue (clock x') = 2 * rx.tape.val := by rw [hxe']; simp [encodeConcrete, clockCode_value]
    have hyc : binaryValue (clock y') = 2 * ry.tape.val := by rw [hye']; simp [encodeConcrete, clockCode_value]
    have htle : rx.tape.val ≤ ry.tape.val := by omega
    have hrc : Γ.toGame.ReplyConsistent rx ry := by
      constructor
      · intro hq; funext i
        have hg : ∀ (idx : Fin (2 * Γ.a₁ + 2 * Γ.a₂)), idx.val < 2 * Γ.a₁ →
            ∀ j, gameGuardProp Γ.q₁ Γ.q₂ Γ.a₁ Γ.a₂ idx j → features x' j = features y' j := by
          intro idx hidx j hgj; rw [hxe', hye']; simp only [encodeConcrete, features_assemble]
          by_cases hj0 : j.val = 0
          · simp [hj0]
          · have hj1 : j.val < 1 + Γ.q₁ := by simpa [gameGuardProp, gameGuardBool, hj0, hidx] using hgj
            simp only [hj0, hj1, ↓reduceDIte]; exact congrFun hq ⟨j.val - 1, by omega⟩
        have e0 := hr ⟨2 * i.val, by omega⟩ (hg ⟨2 * i.val, by omega⟩ (by dsimp; omega))
        have e1 := hr ⟨2 * i.val + 1, by omega⟩ (hg ⟨2 * i.val + 1, by omega⟩ (by dsimp; omega))
        rw [hxe', hye'] at e0 e1; simp only [encodeConcrete, replies_assemble,
          show 2 * i.val < 2 * Γ.a₁ by omega, show 2 * i.val + 1 < 2 * Γ.a₁ by omega, ↓reduceDIte,
          show (2 * i.val) / 2 = i.val by omega, show (2 * i.val + 1) / 2 = i.val by omega,
          show (2 * i.val) % 2 = 0 by omega, show (2 * i.val + 1) % 2 = 1 by omega] at e0 e1
        cases h1 : rx.reply₁ i <;> cases h2 : ry.reply₁ i
        · rfl
        · rw [h1, h2] at e1; exact absurd (e1 rfl) (by decide)
        · rw [h1, h2] at e0; exact absurd (e0 rfl) (by decide)
        · rfl
      · intro hq; funext j
        have hg : ∀ (idx : Fin (2 * Γ.a₁ + 2 * Γ.a₂)), ¬ idx.val < 2 * Γ.a₁ →
            ∀ k, gameGuardProp Γ.q₁ Γ.q₂ Γ.a₁ Γ.a₂ idx k → features x' k = features y' k := by
          intro idx hidx k hgk; rw [hxe', hye']; simp only [encodeConcrete, features_assemble]
          by_cases hk0 : k.val = 0
          · simp [hk0]
          · have hk1 : ¬ k.val < 1 + Γ.q₁ := by
              have : 1 + Γ.q₁ ≤ k.val := by simpa [gameGuardProp, gameGuardBool, hk0, hidx] using hgk
              omega
            simp only [hk0, hk1, ↓reduceDIte]; exact congrFun hq ⟨k.val - (1 + Γ.q₁), by omega⟩
        have e0 := hr ⟨2 * Γ.a₁ + 2 * j.val, by omega⟩ (hg ⟨2 * Γ.a₁ + 2 * j.val, by omega⟩ (by dsimp; omega))
        have e1 := hr ⟨2 * Γ.a₁ + 2 * j.val + 1, by omega⟩ (hg ⟨2 * Γ.a₁ + 2 * j.val + 1, by omega⟩ (by dsimp; omega))
        rw [hxe', hye'] at e0 e1; simp only [encodeConcrete, replies_assemble,
          show ¬ 2 * Γ.a₁ + 2 * j.val < 2 * Γ.a₁ by omega,
          show ¬ 2 * Γ.a₁ + 2 * j.val + 1 < 2 * Γ.a₁ by omega, ↓reduceDIte,
          show (2 * Γ.a₁ + 2 * j.val - 2 * Γ.a₁) / 2 = j.val by omega,
          show (2 * Γ.a₁ + 2 * j.val + 1 - 2 * Γ.a₁) / 2 = j.val by omega,
          show (2 * Γ.a₁ + 2 * j.val - 2 * Γ.a₁) % 2 = 0 by omega,
          show (2 * Γ.a₁ + 2 * j.val + 1 - 2 * Γ.a₁) % 2 = 1 by omega] at e0 e1
        cases h1 : rx.reply₂ j <;> cases h2 : ry.reply₂ j
        · rfl
        · rw [h1, h2] at e1; exact absurd (e1 rfl) (by decide)
        · rw [h1, h2] at e0; exact absurd (e0 rfl) (by decide)
        · rfl
    refine ⟨?_, hrc⟩
    rcases Nat.lt_or_eq_of_le htle with hlt | heq
    · exact hlt
    · exfalso; apply hne
      have hte : rx.tape = ry.tape := Fin.ext heq
      have h1 := hrc.1 (congrArg Γ.toGame.question₁ hte)
      have h2 := hrc.2 (congrArg Γ.toGame.question₂ hte)
      have hre : rx = ry := by
        have aux : ∀ a b : GameDAG.GameRecord Γ.r Γ.a₁ Γ.a₂,
            a.tape = b.tape → a.reply₁ = b.reply₁ → a.reply₂ = b.reply₂ → a = b := by
          rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl rfl; rfl
        exact aux rx ry hte h1 h2
      exact hxe'.trans ((congrArg (encodeConcrete Γ) hre).trans hye'.symm)
  · refine ⟨clock_lt_implies_binary_lt (by rw [hpclk, hpclk]; simp),
      hcompat_p rec rec false true (by rw [hpclk, hpclk]; simp) (fun _ h => by cases h),
      ?_, ?_, fun _ _ _ _ => trivial⟩
    · change (gameOutputCircuit Γ).eval (encodeConcrete Γ rec) ≠ (gameOutputCircuit Γ).eval (zeroTranscript _)
      rw [encodeConcrete_eval_true Γ rec ha, hbot]; decide
    · change (gameOutputCircuit Γ).eval (sepConcrete Γ rec.tape) = (gameOutputCircuit Γ).eval (zeroTranscript _)
      rw [hsep, hbot]
  · refine ⟨clock_lt_implies_binary_lt (by rw [hpclk, hpclk]; simp; exact Nat.lt_of_lt_of_le (by omega) le_rfl), fun p q => ?_⟩
    exact hcompat_p x y p q (by rw [hpclk, hpclk]; cases p <;> cases q <;> simp <;> omega)
      (fun _ _ => hrc)

theorem compileGameToRank_queries (Γ : SuccinctTwoProverGame) (K : Nat) :
    (compileGameToRank Γ K).queries = Γ.r + 2 + Γ.q₁ + Γ.q₂ + 2 * (Γ.a₁ + Γ.a₂) := by
  dsimp [compileGameToRank, gameQueryCount]; omega

theorem compileGameToRank_rank (Γ : SuccinctTwoProverGame) (K : Nat) {M : Nat}
    (hM : Γ.OptimalCount M) :
    IsRank (compileGameToRank Γ K).signs.graph (compileGameToRank Γ K).outputCircuit.eval
      (topSystem (compileGameToRank Γ K).queries) (2 * M) :=
  (compileGameToRank_encoding Γ K).rank_eq_twice_optimum hM

private theorem gameOutputFormula_size (r q₁ q₂ a₁ a₂ tot : Nat)
    (hdim : gameQueryCount r q₁ q₂ a₁ a₂ ≤ tot)
    (qw1 : Fin q₁ → Fin tot) (qw2 : Fin q₂ → Fin tot) (aw : Fin tot) :
    (gameOutputFormula r q₁ q₂ a₁ a₂ tot hdim qw1 qw2 aw).size ≤
      16 + 10 * q₁ + 10 * q₂ + 10 * a₁ + 10 * a₂ := by
  unfold gameOutputFormula; dsimp only
  have h1 := UnboundedFormula.size_all_le
    (fun i : Fin q₁ => UnboundedFormula.agree (.input ⟨r + 1 + 1 + i.val, by dsimp [gameQueryCount] at hdim; omega⟩) (.input (qw1 i)))
    10 (fun _ => by simp [UnboundedFormula.size_agree])
  have h2 := UnboundedFormula.size_all_le
    (fun j : Fin q₂ => UnboundedFormula.agree (.input ⟨r + 1 + 1 + q₁ + j.val, by dsimp [gameQueryCount] at hdim; omega⟩) (.input (qw2 j)))
    10 (fun _ => by simp [UnboundedFormula.size_agree])
  have h3 := UnboundedFormula.size_all_le
    (fun i : Fin a₁ => UnboundedFormula.xor
      (UnboundedFormula.input (⟨r + 1 + (1 + (q₁ + q₂)) + 2 * i.val, by dsimp [gameQueryCount] at hdim; omega⟩ : Fin tot))
      (UnboundedFormula.input (⟨r + 1 + (1 + (q₁ + q₂)) + 2 * i.val + 1, by dsimp [gameQueryCount] at hdim; omega⟩ : Fin tot)))
    10 (fun _ => by simp [UnboundedFormula.xor])
  have h4 := UnboundedFormula.size_all_le
    (fun j : Fin a₂ => UnboundedFormula.xor
      (UnboundedFormula.input (⟨r + 1 + (1 + (q₁ + q₂)) + 2 * a₁ + 2 * j.val, by dsimp [gameQueryCount] at hdim; omega⟩ : Fin tot))
      (UnboundedFormula.input (⟨r + 1 + (1 + (q₁ + q₂)) + 2 * a₁ + 2 * j.val + 1, by dsimp [gameQueryCount] at hdim; omega⟩ : Fin tot)))
    10 (fun _ => by simp [UnboundedFormula.xor])
  simp only [UnboundedFormula.size_both, UnboundedFormula.size_neg, UnboundedFormula.size_input]
  omega

theorem compileGameToRank_size (Γ : SuccinctTwoProverGame) (K : Nat) :
    (compileGameToRank Γ K).outputCircuit.gateCount = Γ.totalGates + 1 ∧
    (compileGameToRank Γ K).outputCircuit.formulaNodes ≤
      Γ.totalFormulaNodes + 16 + 10 * Γ.q₁ + 10 * Γ.q₂ + 10 * Γ.a₁ + 10 * Γ.a₂ := by
  unfold compileGameToRank gameOutputCircuit SuccinctTwoProverGame.totalGates
    SuccinctTwoProverGame.totalFormulaNodes
  dsimp only
  constructor
  · change _ + 1 = _
    rw [CircuitBody.embed_gateCount, CircuitBody.embedFamily_gateCount, CircuitBody.embedFamily_gateCount]
    simp [CircuitBody.empty]
  · change (CircuitBody.push _ _).formulaNodes ≤ _
    rw [CircuitBody.push_formulaNodes, CircuitBody.embed_formulaNodes,
        CircuitBody.embedFamily_formulaNodes, CircuitBody.embedFamily_formulaNodes]
    have h0 : (CircuitBody.empty (gameQueryCount Γ.r Γ.q₁ Γ.q₂ Γ.a₁ Γ.a₂)).formulaNodes = 0 := rfl
    rw [h0, Nat.zero_add]
    refine Nat.le_trans (Nat.add_le_add_left (gameOutputFormula_size Γ.r Γ.q₁ Γ.q₂ Γ.a₁ Γ.a₂ _ _ _ _ _) _) ?_
    omega

/-! ### R3: Bidirectional exact affine equivalence and round-trip cost -/

theorem r3_game_value_zero (I : GlobalRankEncoding.Instance) (hq : I.queries = 0) {a : Nat}
    (ha : IsRank I.signs.graph I.outputCircuit.eval (topSystem I.queries) a) : a = 0 := by
  obtain ⟨α, hα, heq⟩ := compileGlobalBlockGraph_rank I ha
  have hα0 : α = 0 := by
    obtain ⟨⟨S, hS, hSc⟩, _⟩ := hα
    have hSe : S = ∅ := by
      ext u; simp only [Finset.notMem_empty, iff_false]; intro hu
      have hv := (compileGlobalBlockGraph_valid_iff I u).mp (hS.1 u hu)
      have h1 : binaryValue (transcriptToBlock u false) < 1 := by simpa [hq] using binary_bound (transcriptToBlock u false)
      have h2 : binaryValue (transcriptToBlock u true) < 1 := by simpa [hq] using binary_bound (transcriptToBlock u true)
      have := hv.1; omega
    rw [hSe, Finset.card_empty] at hSc; exact hSc.symm
  have hze : zeroTranscript I.queries = fun _ => true := funext fun i => by rw [hq] at i; exact i.elim0
  rw [heq, hα0, hze, ite_eq_left rfl]

theorem r3_game_value_affine (I : GlobalRankEncoding.Instance) (hq : 1 ≤ I.queries) {a : Nat}
    (ha : IsRank I.signs.graph I.outputCircuit.eval (topSystem I.queries) a) :
    let N := 2 ^ (I.queries - 1)
    let δ := if I.outputCircuit.eval (zeroTranscript I.queries) =
      I.outputCircuit.eval (fun _ => true) then 0 else 1
    let Γ := compileConflictGame (compileGlobalBlockGraph I) (I.queries - 1)
    δ ≤ a ∧ (a - δ) % 2 = 0 ∧
    Γ.OptimalCount (N * (N - 1) + (a - δ) / 2) ∧
    (∀ M, Γ.OptimalCount M →
      a = 2 * M - 2 * (N * (N - 1)) + δ ∧
      2 * (N : ℚ) ^ 2 * ((M : ℚ) / (N : ℚ) ^ 2) + (δ : ℚ) = 2 * ((N * (N - 1) : Nat) : ℚ) + (a : ℚ) ∧
      2 * (N : ℝ) ^ 2 * ((M : ℝ) / (N : ℝ) ^ 2) + (δ : ℝ) = 2 * ((N * (N - 1) : Nat) : ℝ) + (a : ℝ)) := by
  intro N δ Γ
  obtain ⟨α, hα, heq⟩ := compileGlobalBlockGraph_rank I ha
  have hlt := exactRankVal_lt_two_pow (fun _ _ _ _ _ => trivial) ha
  have h2N : 2 ^ I.queries = 2 * N := by
    dsimp only [N]; have hq1 : I.queries = (I.queries - 1) + 1 := by omega
    conv_lhs => rw [hq1, Nat.pow_succ']
  have hαle : α ≤ N := by change a = 2 * α + δ at heq; omega
  have hδ : δ ≤ a := by change a = 2 * α + δ at heq; omega
  have hmod : (a - δ) % 2 = 0 := by change a = 2 * α + δ at heq; omega
  have hdiv : (a - δ) / 2 = α := by change a = 2 * α + δ at heq; omega
  have hopt : Γ.OptimalCount (N * (N - 1) + α) := by
    have := compileConflictGame_optimal (compileGlobalBlockGraph I) (I.queries - 1) hα
    rwa [Nat.min_eq_right hαle] at this
  refine ⟨hδ, hmod, hdiv ▸ hopt, fun M hM => ?_⟩
  have hMeq : M = N * (N - 1) + α := Γ.optCount_unique hM hopt
  have haNat : 2 * M + δ = 2 * (N * (N - 1)) + a := by change a = 2 * α + δ at heq; omega
  have hNpos : 0 < N := Nat.two_pow_pos _
  refine ⟨by omega, ?_, ?_⟩
  · have hNq : ((N : ℚ) ^ 2) ≠ 0 := by positivity
    rw [mul_assoc, mul_div_cancel₀ _ hNq]
    exact_mod_cast haNat
  · have hNr : ((N : ℝ) ^ 2) ≠ 0 := by positivity
    rw [mul_assoc, mul_div_cancel₀ _ hNr]
    exact_mod_cast haNat

theorem r3_roundTrip_exact (I : GlobalRankEncoding.Instance) (hq : 1 ≤ I.queries) {a : Nat}
    (ha : IsRank I.signs.graph I.outputCircuit.eval (topSystem I.queries) a) :
    let N := 2 ^ (I.queries - 1)
    let δ := if I.outputCircuit.eval (zeroTranscript I.queries) =
      I.outputCircuit.eval (fun _ => true) then 0 else 1
    (roundTrip I).queries = 12 * I.queries + 2 ∧
    IsRank (roundTrip I).signs.graph (roundTrip I).outputCircuit.eval
      (topSystem (roundTrip I).queries) (a - δ + 2 * (N * (N - 1))) := by
  intro N δ
  obtain ⟨hδ, hmod, hopt, _⟩ := r3_game_value_affine I hq ha
  constructor
  · unfold roundTrip
    rw [compileGameToRank_queries]
    dsimp [compileConflictGame, compileGlobalBlockGraph]; omega
  · have hr := compileGameToRank_rank _ 0 hopt
    have heq : 2 * (N * (N - 1) + (a - δ) / 2) = a - δ + 2 * (N * (N - 1)) := by omega
    exact heq ▸ hr

theorem r3_roundTrip_size (I : GlobalRankEncoding.Instance) :
    (roundTrip I).outputCircuit.gateCount = 6 * I.outputCircuit.gateCount + 8 ∧
    (roundTrip I).outputCircuit.formulaNodes ≤
      6 * I.outputCircuit.formulaNodes + 276 * I.queries + 216 * I.queries * I.queries + 244 := by
  let G := compileGlobalBlockGraph I
  let Γ := compileConflictGame G (I.queries - 1)
  obtain ⟨hb, hvg, hvf, heg, hef⟩ := compileGlobalBlockGraph_size I
  obtain ⟨hr, hq1, hq2, ha1, ha2, htg, htf⟩ := compileConflictGame_size G (I.queries - 1)
  obtain ⟨hcg, hcf⟩ := compileGameToRank_size Γ 0
  have hq : 2 * (18 * I.queries * I.queries) + 2 * (90 * I.queries * I.queries) = 216 * I.queries * I.queries := by ring
  change (compileGameToRank Γ 0).outputCircuit.gateCount = _ ∧
    (compileGameToRank Γ 0).outputCircuit.formulaNodes ≤ _
  constructor
  · exact hcg.trans (by rw [htg, hvg, heg]; omega)
  · rw [hq1, hq2, ha1, ha2] at hcf
    refine hcf.trans ?_
    rw [show Γ.totalFormulaNodes = (compileConflictGame G (I.queries - 1)).totalFormulaNodes from rfl]
    simp only [Nat.add_assoc]
    refine (Nat.add_le_add_right htf _).trans ?_
    have hvf' : G.valid.formulaNodes ≤ 3 * I.outputCircuit.formulaNodes + 28 + 13 * I.queries + 18 * I.queries * I.queries := hvf
    have hef' : G.edge.formulaNodes ≤ 25 + 68 * I.queries + 90 * I.queries * I.queries := hef
    have hb' : G.addrBits = 2 * I.queries := hb
    omega

end NPOracle.ReverseGame
