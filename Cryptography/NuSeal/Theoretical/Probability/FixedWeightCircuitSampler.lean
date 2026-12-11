import Theoretical.Probability.FixedWeightCircuit

/-! The exact original fixed-weight sampler, as a polynomial NAND graph on
only the original fair-bit tape. True constants are synthesized by NAND. -/
set_option maxHeartbeats 4000000
namespace NuSeal.FixedWeightCircuit
open NandArithmetic InnerMatrixScheme ModuloSampler

/-- Initialize rank, public weight, and true registers from the rank and two pins. -/
def initRegisters (M H : Nat) : Circuit (width M + 2) (stateSize M) :=
  (Circuit.select (fun i : Fin (width M) => i.castAdd 2)).fanout
    ((Circuit.constWord (KESelectorCircuit.one (width M)) (width M) H).fanout
      (Circuit.select (fun _ : Fin 1 => KESelectorCircuit.one (width M))))

@[simp] theorem initRegisters_gates (M H : Nat) : (initRegisters M H).gates = 1 := by
  simp [initRegisters]

theorem initRegisters_eval (M H : Nat) (r : Fin (width M) → Bool) :
    (initRegisters M H).eval (KESelectorCircuit.pinned r) = state r (natWord (width M) H) := by
  simp only [initRegisters, Circuit.eval_fanout, Circuit.eval_select,
    Circuit.eval_constWord _ _ _ _ (KESelectorCircuit.pinned_one r)]
  unfold state adderInputs
  apply congrArg₂ Fin.append
  · funext i; simp
  · apply congrArg (Fin.append (natWord (width M) H))
    funext i; simp

/-- Rank-only input: manufacture both constants from its unrestricted first bit. -/
def unrankFromRank (M H : Nat) : Circuit (width M) M :=
  ((Circuit.select id).fanout (KESelectorCircuit.constants ⟨0, by simp [width]⟩)).comp
    ((initRegisters M H).comp (unrankCircuit M M))

@[simp] theorem unrankFromRank_gates (M H : Nat) :
    (unrankFromRank M H).gates = 4 + M * stepBudget M := by
  simp [unrankFromRank]; omega

theorem unrankFromRank_eval (M H : Nat) (hH : H ≤ M) (r : Fin (width M) → Bool) :
    (unrankFromRank M H).eval r = unrank M H (wordValue r) := by
  have hp : Fin.append r ((KESelectorCircuit.constants ⟨0, by simp [width]⟩).eval r) =
      KESelectorCircuit.pinned r := by rw [KESelectorCircuit.constants_eval]; rfl
  simp only [unrankFromRank, Circuit.eval_comp, Circuit.eval_fanout, Circuit.eval_select,
    Function.comp_id]
  rw [hp, initRegisters_eval]
  have hfit : H < 2 ^ (width M) := lt_of_le_of_lt hH
    (lt_trans (Nat.lt_succ_self M) (Nat.lt_two_pow_self (n := M+1)))
  rw [unrankCircuit_eval M M le_rfl _ _ (by rw [wordValue_natWord _ _ hfit]; exact hH),
    wordValue_natWord _ _ hfit]

/-- NAND long division followed by sequential combinatorial unranking. -/
def fixedCircuit {n : Nat} (seed : Fin n) (M H : Nat) : Circuit n M :=
  (ModuloSamplerTM2.moduloCircuit seed (width M) (M.choose H)).comp (unrankFromRank M H)

def gateBudget (n M : Nat) :=
  8 + n * (48 * (M+2) + 2) + M * (192 * (M+1)^2 + 256 * (M+1) + 26)

@[simp] theorem fixedCircuit_gates {n : Nat} (seed : Fin n) (M H : Nat) :
    (fixedCircuit seed M H).gates = gateBudget n M := by
  simp only [fixedCircuit, Circuit.gates_comp, ModuloSamplerTM2.moduloCircuit_gates,
    unrankFromRank_gates, ModuloSamplerTM2.gateBudget, gateBudget, stepBudget, lookupBudget, width]
  ring

/-- Every original raw tape gives exactly the original function, bit for bit. -/
theorem fixedCircuit_eval {n : Nat} (seed : Fin n) (M H : Nat) (hH : H ≤ M)
    (bits : Fin n → Bool) :
    (fixedCircuit seed M H).eval bits = unrank M H (bitsNat bits % M.choose H) := by
  rw [fixedCircuit, Circuit.eval_comp, unrankFromRank_eval M H hH,
    ModuloSamplerTM2.moduloCircuit_value seed (width M) (M.choose H)
      (Nat.choose_pos hH) (choose_fits M M H le_rfl).le]

theorem rankWidth_pos (c : Config) (hn : 0 < c.n) : 0 < c.rankWidth := by
  unfold Config.rankWidth
  omega

/-- Original Config tape width and output length, with no extra input pins. -/
def samplerCircuit (c : Config) (hn : 0 < c.n) : Circuit c.rankWidth c.m :=
  fixedCircuit ⟨0, rankWidth_pos c hn⟩ c.m c.h

def sampler (c : Config) (bits : Fin c.rankWidth → Bool) : Fin c.m → Bool :=
  unrank c.m c.h (bitsNat bits % c.m.choose c.h)

@[simp] theorem samplerCircuit_gates (c : Config) (hn : 0 < c.n) :
    (samplerCircuit c hn).gates = gateBudget c.rankWidth c.m := fixedCircuit_gates _ _ _

theorem samplerCircuit_eval (c : Config) (hn : 0 < c.n) (bits : Fin c.rankWidth → Bool) :
    (samplerCircuit c hn).eval bits = sampler c bits :=
  fixedCircuit_eval _ _ _ (Nat.div_le_self _ _) bits

theorem samplerCircuit_sampleX (c : Config) (hn : 0 < c.n) (tape : KeyTape c) :
    (samplerCircuit c hn).eval tape.2 = sampleX c tape := samplerCircuit_eval c hn tape.2

theorem samplerCircuit_weight (c : Config) (hn : 0 < c.n) (bits : Fin c.rankWidth → Bool) :
    weight ((samplerCircuit c hn).eval bits) = c.h := by
  rw [samplerCircuit_eval]
  exact unrank_weight _ _ _ (Nat.div_le_self _ _)
    (Nat.mod_lt _ (Nat.choose_pos (Nat.div_le_self _ _)))

/-- Original numeric compiler parameters discharge the nonempty-tape premise. -/
noncomputable def compilerCircuit (p : Compiler.Parameters) :
    Circuit (Config.ofCompiler p).rankWidth (Config.ofCompiler p).m :=
  samplerCircuit (Config.ofCompiler p) (Compiler.parameter_n_pos p)

theorem compilerCircuit_eval (p : Compiler.Parameters)
    (bits : Fin (Config.ofCompiler p).rankWidth → Bool) :
    (compilerCircuit p).eval bits = sampler (Config.ofCompiler p) bits :=
  samplerCircuit_eval _ _ bits

/-- The original tape width is linear in m+n, despite the numerical binomial modulus. -/
theorem rankWidth_le (c : Config) : c.rankWidth ≤ c.m + 1 + 2 * c.n := by
  have hc : Nat.clog 2 (c.m.choose c.h) ≤ c.m + 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (choose_fits c.m c.m c.h le_rfl).le
  unfold Config.rankWidth
  omega

end NuSeal.FixedWeightCircuit
