import Theoretical.Quantum.QuantumTranslateModel
import Theoretical.Quantum.QuantumCompile
import Theoretical.Quantum.QuantumCompileReplace
import Theoretical.Quantum.QuantumCompileM6
import Theoretical.Witness.UniformQuantumCircuit
import Theoretical.Quantum.OrderedBitPhase
import Paper.Activation
import Theoretical.Witness.LayerQuery

open scoped BigOperators

namespace NPOracle.OracleDiagonal.QuantumTranslate

open QuantumQuery QuantumQuery.GateCircuit QuantumQuery.GateCompile
open QuantumOracleCircuit UniformQuantumCircuit QuantumReplace

section Helpers

private theorem mapM_append {α β : Type} (f : α → Option β) :
    ∀ (xs ys : List α) (ax ay : List β),
      xs.mapM f = some ax → ys.mapM f = some ay → (xs ++ ys).mapM f = some (ax ++ ay) := by
  intro xs ys ax ay hx hy; simp [List.mapM_append, hx, hy]

private theorem mapM_length {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp [List.mapM_nil] at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    rcases h with ⟨b, _, rest, hrest, rfl⟩
    simp [mapM_length f xs rest hrest]

private theorem foldr_max_le : ∀ (xs : List Nat) (x : Nat), x ∈ xs → x ≤ xs.foldr max 0
  | [], _, hx => by cases hx
  | a :: xs, x, hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact le_max_left _ _
    · exact (foldr_max_le xs x hx').trans (le_max_right _ _)

private theorem flatMap_length_le {α β : Type} (B : Nat) (f : α → List β) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length ≤ B) → (xs.flatMap f).length ≤ B * xs.length
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have h1 := h x List.mem_cons_self
    have h2 := flatMap_length_le B f xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

private theorem le_pow_add_const (q d C : Nat) (_hC : 1 ≤ C) (hq : C ≤ q + 1) :
    C * (q + 1) ^ d ≤ (q + 1) ^ (d + 1) := by
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ hq

private theorem program_state_eq_foldl {G V C : Type} {lib : Library G} {wires : Nat}
    (ver : VerifierLibrary V C) (p : Program lib V wires) (O : Oracle) :
    ∀ (k : Nat), k ≤ p.stages.length →
      p.state ver k O =
        (p.stages.take k).foldl (fun st s => eval s.gates (s.applyOracle ver O st)) p.start
  | 0, _ => rfl
  | k + 1, hk => by
    have hlt : k < p.stages.length := hk
    simp only [Program.state, runPrefix, Program.stage, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact congrArg (fun st => eval (p.stages[k]'hlt).gates ((p.stages[k]'hlt).applyOracle ver O st))
      (program_state_eq_foldl ver p O k hlt.le)

end Helpers

section GateLibraryCompilation

theorem maxListAux_le {G₁ G₂ : Type} {lib₁ : Library G₁} {lib₂ : Library G₂} {w : Nat}
    (C : LibraryCompilation lib₁ lib₂) (gs : List (Call lib₁ w)) :
    ∀ c ∈ gs, C.aux c.gate ≤ maxListAux C gs := fun _c hc =>
  foldr_max_le _ _ (List.mem_map_of_mem hc)

theorem programMaxAux_le {G₁ G₂ V : Type} {lib₁ : Library G₁} {lib₂ : Library G₂} {w : Nat}
    (C : LibraryCompilation lib₁ lib₂) (p : Program lib₁ V w) :
    (∀ c ∈ p.prepare, C.aux c.gate ≤ programMaxAux C p) ∧
    (∀ s ∈ p.stages, ∀ c ∈ s.gates, C.aux c.gate ≤ programMaxAux C p) :=
  ⟨fun c hc => (maxListAux_le C p.prepare c hc).trans (le_max_left _ _),
   fun s hs c hc => (maxListAux_le C s.gates c hc).trans
     ((foldr_max_le (p.stages.map fun s => maxListAux C s.gates) (maxListAux C s.gates)
       (List.mem_map.mpr ⟨s, hs, rfl⟩)).trans (le_max_right _ _))⟩

theorem gateProgramMaxAux_le {G₁ G₂ Addr : Type} {lib₁ : Library G₁} {lib₂ : Library G₂} {w : Nat}
    (C : LibraryCompilation lib₁ lib₂) (p : GateQueryProgram lib₁ Addr w) :
    (∀ c ∈ p.prepare, C.aux c.gate ≤ gateProgramMaxAux C p) ∧
    (∀ s ∈ p.stages, ∀ c ∈ s.gates, C.aux c.gate ≤ gateProgramMaxAux C p) :=
  ⟨fun c hc => (maxListAux_le C p.prepare c hc).trans (le_max_left _ _),
   fun s hs c hc => (maxListAux_le C s.gates c hc).trans
     ((foldr_max_le (p.stages.map fun s => maxListAux C s.gates) (maxListAux C s.gates)
       (List.mem_map.mpr ⟨s, hs, rfl⟩)).trans (le_max_right _ _))⟩

/-- Replace the low `m` bits of `b : Bits n` with `p : Bits m`. -/
private def joinBits {m n : Nat} (p : Bits m) (b : Bits n) : Bits n :=
  fun i => if hi : i.val < m then p ⟨i.val, hi⟩ else b i

private theorem joinBits_lt {m n : Nat} (h : m ≤ n) (p : Bits m) (b : Bits n) (i : Fin m) :
    joinBits p b ⟨i.val, lt_of_lt_of_le i.isLt h⟩ = p i := by
  simp [joinBits, i.isLt]

private theorem joinBits_ge {m n : Nat} (p : Bits m) (b : Bits n) (i : Fin n) (hi : m ≤ i.val) :
    joinBits p b i = b i := by
  simp [joinBits, Nat.not_lt_of_ge hi]

private theorem joinBits_restrict {m n : Nat} (h : m ≤ n) (b : Bits n) :
    joinBits (restrictBits h b) b = b := by
  funext i; by_cases hi : i.val < m <;> simp [joinBits, restrictBits, hi]

private theorem call_eval_embed_fiber {G : Type} {lib : Library G} {m n : Nat} (h : m ≤ n)
    (d : Call lib m) (x : State n) (b : Bits n) :
    (WithLp.toLp 2 fun p : Bits m => (embedCall h d).eval x (joinBits p b)) =
      d.eval (WithLp.toLp 2 fun p : Bits m => x (joinBits p b)) := by
  apply PiLp.ext; intro p
  let k := lib.arity d.gate
  have fits1 : k ≤ m := d.fits
  have fits2 : k ≤ n := d.fits.trans h
  let p2 := embedPerm h d.order
  let jb := joinBits p b
  have hcoord : ∀ (u : Bits k) (i : Fin n), m ≤ i.val →
      (wireLayout fits2 p2).symm (u, (wireLayout fits2 p2 jb).2) i = b i := by
    intro u i hi
    have hge : k ≤ i.val := fits1.trans hi
    let j : Fin (n - k) := ⟨i.val - k, by omega⟩
    have hieq : i = p2 ⟨k + j.val, by omega⟩ := by
      rw [embedPerm_ge h d.order ⟨k + j.val, by omega⟩ (by dsimp [j]; omega)]
      exact Fin.ext (by dsimp [j]; omega)
    conv_lhs => rw [hieq]
    rw [wireLayout_symm_of_ge fits2 p2 u _ j, wireLayout_snd fits2 p2 jb j, ← hieq]
    exact joinBits_ge p b i hi
  have hlt : ∀ (u : Bits k) (i : Fin m),
      (wireLayout fits2 p2).symm (u, (wireLayout fits2 p2 jb).2) ⟨i.val, lt_of_lt_of_le i.isLt h⟩ =
        (wireLayout fits1 d.order).symm (u, (wireLayout fits1 d.order p).2) i := by
    intro u i
    obtain ⟨r, rfl⟩ := d.order.surjective i
    have hpe : (⟨(d.order r).val, lt_of_lt_of_le (d.order r).isLt h⟩ : Fin n) =
        p2 ⟨r.val, lt_of_lt_of_le r.isLt h⟩ := (embedPerm_lt h d.order r).symm
    rw [hpe]
    by_cases hr : r.val < k
    · let r' : Fin k := ⟨r.val, hr⟩
      have he1 : (⟨r.val, lt_of_lt_of_le r.isLt h⟩ : Fin n) = ⟨r'.val, lt_of_lt_of_le r'.isLt fits2⟩ := rfl
      have he2 : r = ⟨r'.val, lt_of_lt_of_le r'.isLt fits1⟩ := rfl
      rw [he1, wireLayout_symm_of_lt fits2 p2 u _ r']
      conv_rhs => rw [he2]
      rw [wireLayout_symm_of_lt fits1 d.order u _ r']
    · let j₁ : Fin (m - k) := ⟨r.val - k, by omega⟩
      let j₂ : Fin (n - k) := ⟨r.val - k, by omega⟩
      have he1 : (⟨r.val, lt_of_lt_of_le r.isLt h⟩ : Fin n) = ⟨k + j₂.val, by omega⟩ :=
        Fin.ext (by dsimp [j₂]; omega)
      have he2 : r = ⟨k + j₁.val, by omega⟩ := Fin.ext (by dsimp [j₁]; omega)
      rw [he1, wireLayout_symm_of_ge fits2 p2 u _ j₂]
      conv_rhs => rw [he2]
      rw [wireLayout_symm_of_ge fits1 d.order u _ j₁, wireLayout_snd, wireLayout_snd, ← he1, ← he2, ← hpe]
      exact joinBits_lt h p b (d.order r)
  have hfst : (wireLayout fits2 p2 jb).1 = (wireLayout fits1 d.order p).1 := by
    funext i; rw [wireLayout_fst, wireLayout_fst]
    exact (congrArg jb (embedPerm_lt h d.order ⟨i.val, lt_of_lt_of_le i.isLt fits1⟩)).trans
      (joinBits_lt h p b _)
  have hslice : slice (basisRelabel (wireLayout fits2 p2) x) (wireLayout fits2 p2 jb).2 =
      slice (basisRelabel (wireLayout fits1 d.order) (WithLp.toLp 2 fun q : Bits m => x (joinBits q b)))
        (wireLayout fits1 d.order p).2 := by
    apply PiLp.ext; intro u
    change x ((wireLayout fits2 p2).symm (u, (wireLayout fits2 p2 jb).2)) =
      x (joinBits ((wireLayout fits1 d.order).symm (u, (wireLayout fits1 d.order p).2)) b)
    apply congrArg x; funext i
    by_cases hi : i.val < m
    · rw [show i = ⟨i.val, lt_of_lt_of_le hi h⟩ from rfl]
      exact (hlt u ⟨i.val, hi⟩).trans (by simp [joinBits, hi])
    · exact (hcoord u i (Nat.le_of_not_lt hi)).trans (by simp [joinBits, hi])
  change (embedCall h d).eval x jb = d.eval (WithLp.toLp 2 fun q : Bits m => x (joinBits q b)) p
  simp only [Call.eval, embedCall, blockAction, basisRelabel_apply, Equiv.symm_symm]
  exact congrArg₂ (fun s u => (lib.action d.gate s : State k) u) hslice hfst

private theorem eval_embedGates_fiber {G : Type} {lib : Library G} {m n : Nat} (h : m ≤ n)
    (ds : List (Call lib m)) (x : State n) (b : Bits n) :
    eval (embedGates h ds) x b =
      eval ds (WithLp.toLp 2 fun p : Bits m => x (joinBits p b)) (restrictBits h b) := by
  have hvec : ∀ (x : State n),
      (WithLp.toLp 2 fun p : Bits m => eval (embedGates h ds) x (joinBits p b)) =
        eval ds (WithLp.toLp 2 fun p : Bits m => x (joinBits p b)) := by
    induction ds with
    | nil => intro _; rfl
    | cons d rest ih =>
      intro x
      change (WithLp.toLp 2 fun p : Bits m => eval (embedGates h rest) ((embedCall h d).eval x) (joinBits p b)) =
        eval rest (d.eval (WithLp.toLp 2 fun p : Bits m => x (joinBits p b)))
      rw [ih ((embedCall h d).eval x), call_eval_embed_fiber h d x b]
  have hp := congrFun (congrArg WithLp.ofLp (hvec x)) (restrictBits h b)
  simpa only [joinBits_restrict h b] using hp

private theorem basisPerm_wire_cancel {n : Nat} (route : Equiv.Perm (Fin n)) (x : State n) :
    basisPermutation (wirePermutation route) (basisPermutation (wirePermutation route.symm) x) = x := by
  apply PiLp.ext; intro b
  change x (wirePermutation route.symm |>.symm ((wirePermutation route).symm b)) = x b
  apply congrArg x; funext i; simp [wirePermutation]

private theorem eval_route_list {G : Type} {lib : Library G} {m n : Nat} (h : m ≤ n)
    (ds : List (Call lib m)) (route : Equiv.Perm (Fin n)) (x : State n) :
    eval (ds.map fun d => ⟨d.gate, (embedPerm h d.order).trans route, d.fits.trans h⟩) x =
      basisPermutation (wirePermutation route.symm)
        (eval (embedGates h ds) (basisPermutation (wirePermutation route) x)) := by
  induction ds generalizing x with
  | nil =>
    apply PiLp.ext; intro b
    change x b = x ((wirePermutation route).symm ((wirePermutation route.symm).symm b))
    apply congrArg x; funext i; simp [wirePermutation]
  | cons d rest ih =>
    simp only [List.map_cons, embedGates, eval_cons, Call.eval_route]
    rw [ih _, basisPerm_wire_cancel]; rfl

/-- Any routing permutation sending `0 .. k - 1` to `c.order 0 .. k - 1` and `k .. k + aux - 1`
to clean wires `wires .. wires + aux - 1` executes `C.impl c.gate` identically to `c.eval` on
padded states `padState hw ψ` (covering both `compileCall` and `compileCircuitCode`). -/
theorem eval_compiled_call_perm {G₁ G₂ : Type} {lib₁ : Library G₁} {lib₂ : Library G₂}
    {wires n : Nat} (C : LibraryCompilation lib₁ lib₂) (c : Call lib₁ wires)
    (hw : wires ≤ n) (hmn : lib₁.arity c.gate + C.aux c.gate ≤ n)
    (route : Equiv.Perm (Fin n))
    (harg : ∀ i : Fin (lib₁.arity c.gate),
      route ⟨i.val, lt_of_lt_of_le (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)) hmn⟩ =
        ⟨(c.order ⟨i.val, lt_of_lt_of_le i.isLt c.fits⟩).val,
          lt_of_lt_of_le (c.order _).isLt hw⟩)
    (haux : ∀ j : Fin (C.aux c.gate),
      wires ≤ (route ⟨lib₁.arity c.gate + j.val,
        lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) hmn⟩).val)
    (ψ : State wires) :
    eval ((C.impl c.gate).map fun d =>
        ⟨d.gate, (embedPerm hmn d.order).trans route, d.fits.trans hmn⟩) (padState hw ψ) =
      padState hw (c.eval ψ) := by
  let k := lib₁.arity c.gate
  let a := C.aux c.gate
  let m := k + a
  rw [eval_route_list hmn (C.impl c.gate) route (padState hw ψ)]
  apply PiLp.ext; intro b
  let br : Bits n := b ∘ route
  change eval (embedGates hmn (C.impl c.gate)) (basisPermutation (wirePermutation route) (padState hw ψ)) br =
    padState hw (c.eval ψ) b
  rw [eval_embedGates_fiber hmn (C.impl c.gate) _ br]
  have hclean_equiv : ∀ (u : Bits n),
      CleanAbove (m := wires) (u ∘ route.symm) ↔ ∀ i : Fin n, wires ≤ (route i).val → u i = false := by
    intro u; constructor
    · intro hc i hi
      have := hc (route i) hi
      simpa [Function.comp_apply] using this
    · intro hc i hi
      have := hc (route.symm i) (by simpa using hi)
      exact this
  have hfib_clean : ∀ (p : Bits m),
      CleanAbove (m := wires) (joinBits p br ∘ route.symm) ↔
        CleanAbove (m := k) p ∧ ∀ i : Fin n, m ≤ i.val → wires ≤ (route i).val → b (route i) = false := by
    intro p; rw [hclean_equiv]; constructor
    · intro hc
      refine ⟨fun j hj => ?_, fun i him hiw => ?_⟩
      · let rj : Fin a := ⟨j.val - k, by omega⟩
        have h1 : route ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩ =
            route ⟨k + rj.val, lt_of_lt_of_le (Nat.add_lt_add_left rj.isLt _) hmn⟩ := by
          congr 1; exact Fin.ext (by dsimp [rj]; omega)
        have := hc ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩ (h1 ▸ haux rj)
        simpa [joinBits, j.isLt] using this
      · have := hc i hiw
        simpa [joinBits, Nat.not_lt_of_ge him, br] using this
    · rintro ⟨hp, hrest⟩ i hiw
      by_cases him : i.val < m
      · rw [show joinBits p br i = p ⟨i.val, him⟩ by simp [joinBits, him]]
        by_cases hik : i.val < k
        · have ha' := harg ⟨i.val, hik⟩
          have hlt : (route i).val < wires := by
            have he := congrArg Fin.val ha'
            dsimp at he
            exact (he.symm ▸ (c.order _).isLt)
          omega
        · exact hp ⟨i.val, him⟩ (Nat.le_of_not_lt hik)
      · rw [joinBits_ge p br i (Nat.le_of_not_lt him)]
        exact hrest i (Nat.le_of_not_lt him) hiw
  by_cases htail : ∀ i : Fin n, m ≤ i.val → wires ≤ (route i).val → b (route i) = false
  · let b₀ : Bits wires := restrictBits hw b
    let ψ_slice : State k :=
      slice (basisRelabel (wireLayout c.fits c.order) ψ) (wireLayout c.fits c.order b₀).2
    have hfib_eq : (WithLp.toLp 2 fun p : Bits m =>
        basisPermutation (wirePermutation route) (padState hw ψ) (joinBits p br)) =
        padState (Nat.le_add_right k a) ψ_slice := by
      apply PiLp.ext; intro p
      change padState hw ψ (joinBits p br ∘ route.symm) = padState (Nat.le_add_right k a) ψ_slice p
      simp only [padState_apply]
      by_cases hpk : CleanAbove (m := k) p
      · have hcl : CleanAbove (m := wires) (joinBits p br ∘ route.symm) := (hfib_clean p).mpr ⟨hpk, htail⟩
        simp only [hcl, hpk, decide_true, ite_true]
        change ψ (restrictBits hw (joinBits p br ∘ route.symm)) =
          ψ ((wireLayout c.fits c.order).symm (restrictBits (Nat.le_add_right k a) p,
            (wireLayout c.fits c.order b₀).2))
        apply congrArg ψ; funext w
        obtain ⟨u, rfl⟩ := c.order.surjective w
        by_cases huk : u.val < k
        · let u' : Fin k := ⟨u.val, huk⟩
          have hu1 : u = ⟨u'.val, lt_of_lt_of_le u'.isLt c.fits⟩ := rfl
          conv_rhs => rw [hu1, wireLayout_symm_of_lt c.fits c.order _ _ u']
          have hru := harg u'
          have hinv : route.symm ⟨(c.order u).val, lt_of_lt_of_le (c.order u).isLt hw⟩ =
              ⟨u'.val, lt_of_lt_of_le (Nat.lt_of_lt_of_le u'.isLt (Nat.le_add_right _ _)) hmn⟩ :=
            route.symm_apply_eq.mpr hru.symm
          change joinBits p br (route.symm ⟨(c.order u).val, _⟩) = p ⟨u'.val, _⟩
          rw [hinv]; simp [joinBits, show u'.val < m by omega]
        · let j : Fin (wires - k) := ⟨u.val - k, by omega⟩
          have hu1 : u = ⟨k + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          conv_rhs => rw [hu1, wireLayout_symm_of_ge c.fits c.order _ _ j, wireLayout_snd, ← hu1]
          let idx : Fin n := route.symm ⟨(c.order u).val, lt_of_lt_of_le (c.order u).isLt hw⟩
          have hge_m : m ≤ idx.val := by
            by_contra hltm; push Not at hltm
            by_cases hltk : idx.val < k
            · have ha' := harg ⟨idx.val, hltk⟩
              have he1 : route idx = ⟨(c.order u).val, lt_of_lt_of_le (c.order u).isLt hw⟩ :=
                route.apply_symm_apply _
              have he2 : c.order ⟨idx.val, lt_of_lt_of_le hltk c.fits⟩ = c.order u :=
                Fin.ext (congrArg (Fin.val (n := n)) (ha'.symm.trans he1))
              have := congrArg Fin.val (c.order.injective he2); dsimp at this; omega
            · have ha' := haux ⟨idx.val - k, by omega⟩
              have he1 : route ⟨k + (idx.val - k), lt_of_lt_of_le (by omega) hmn⟩ =
                  ⟨(c.order u).val, lt_of_lt_of_le (c.order u).isLt hw⟩ := by
                rw [show (⟨k + (idx.val - k), _⟩ : Fin n) = idx from Fin.ext (by dsimp; omega)]
                exact route.apply_symm_apply _
              rw [he1] at ha'; exact absurd (c.order u).isLt (Nat.not_lt_of_ge ha')
          change joinBits p br idx = b ⟨(c.order u).val, _⟩
          rw [joinBits_ge p br idx hge_m]
          change b (route idx) = _; simp [idx]
      · have hncl : ¬ CleanAbove (m := wires) (joinBits p br ∘ route.symm) :=
          fun h => hpk ((hfib_clean p).mp h).1
        simp only [hncl, hpk, decide_false, Bool.false_eq_true, ite_false]
    rw [hfib_eq, C.exact c.gate ψ_slice, padState_apply, padState_apply]
    have hcl_iff : CleanAbove (m := k) (restrictBits hmn br) ↔ CleanAbove (m := wires) b := by
      have h1 := hfib_clean (restrictBits hmn br)
      rw [joinBits_restrict hmn br] at h1
      have hbr : br ∘ route.symm = b := by funext i; simp [br]
      rw [hbr] at h1
      exact ⟨fun hk => h1.mpr ⟨hk, htail⟩, fun hb => (h1.mp hb).1⟩
    by_cases hb : CleanAbove (m := wires) b
    · simp only [hb, hcl_iff.mpr hb, decide_true, ite_true]
      have hf : restrictBits (Nat.le_add_right k a) (restrictBits hmn br) =
          (wireLayout c.fits c.order b₀).1 := by
        funext i; rw [wireLayout_fst]
        change b (route ⟨i.val, _⟩) = b ⟨(c.order ⟨i.val, _⟩).val, _⟩
        exact congrArg b (harg i)
      rw [hf]; rfl
    · simp only [hb, show ¬ CleanAbove (m := k) (restrictBits hmn br) from fun h => hb (hcl_iff.mp h),
        decide_false, Bool.false_eq_true, ite_false]
  · have hfib_zero : (WithLp.toLp 2 fun p : Bits m =>
        basisPermutation (wirePermutation route) (padState hw ψ) (joinBits p br)) = 0 := by
      apply PiLp.ext; intro p
      change padState hw ψ (joinBits p br ∘ route.symm) = 0
      rw [padState_clean_vanish hw ψ (fun h => htail ((hfib_clean p).mp h).2)]
    rw [hfib_zero, eval_zero]
    have hnb : ¬ CleanAbove (m := wires) b := by
      intro hb; exact htail (fun i _ hiw => hb (route i) hiw)
    rw [padState_clean_vanish hw _ hnb]; rfl

theorem compileCall_eval {G₁ G₂ : Type} {lib₁ : Library G₁} {lib₂ : Library G₂}
    {wires maxAux : Nat} (C : LibraryCompilation lib₁ lib₂) (c : Call lib₁ wires)
    (haux : C.aux c.gate ≤ maxAux) (ψ : State wires) :
    eval (compileCall C c haux) (padState (Nat.le_add_right wires maxAux) ψ) =
      padState (Nat.le_add_right wires maxAux) (c.eval ψ) := by
  let k := lib₁.arity c.gate
  let a := C.aux c.gate
  have hfit : k + a ≤ wires + maxAux := Nat.add_le_add c.fits haux
  let slots : Fin (k + a) → Fin (wires + maxAux) := fun i =>
    if hi : i.val < k then
      ⟨(c.order ⟨i.val, lt_of_lt_of_le hi c.fits⟩).val, lt_of_lt_of_le (c.order _).isLt (Nat.le_add_right _ _)⟩
    else ⟨wires + (i.val - k), by omega⟩
  have hinj : Function.Injective slots := by
    intro i j hij; dsimp only [slots] at hij
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, dite_true] at hij
      have := c.order.injective (Fin.ext (congrArg (Fin.val (n := wires + maxAux)) hij))
      exact Fin.ext (congrArg (Fin.val (n := wires)) this)
    · simp only [hi, hj, dite_true, dite_false] at hij
      have hv := congrArg (Fin.val (n := wires + maxAux)) hij; dsimp at hv
      have := (c.order ⟨i.val, lt_of_lt_of_le hi c.fits⟩).isLt; omega
    · simp only [hi, hj, dite_true, dite_false] at hij
      have hv := congrArg (Fin.val (n := wires + maxAux)) hij; dsimp at hv
      have := (c.order ⟨j.val, lt_of_lt_of_le hj c.fits⟩).isLt; omega
    · simp only [hi, hj, dite_false] at hij
      have hv := congrArg (Fin.val (n := wires + maxAux)) hij; dsimp at hv; exact Fin.ext (by omega)
  refine eval_compiled_call_perm C c (Nat.le_add_right wires maxAux) hfit (routeCallPerm c haux)
    (fun i => ?_) (fun j => ?_) ψ
  · have h := placePerm_apply slots hfit hinj ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
    exact h.trans (by dsimp only [slots]; rw [dite_eq_left i.isLt])
  · have h := placePerm_apply slots hfit hinj ⟨k + j.val, Nat.add_lt_add_left j.isLt _⟩
    have hnot : ¬ k + j.val < k := by omega
    have heq : routeCallPerm c haux ⟨k + j.val, lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) hfit⟩ =
        ⟨wires + (k + j.val - k), by omega⟩ :=
      h.trans (by dsimp only [slots]; rw [dite_eq_right hnot])
    rw [heq]; dsimp; omega

theorem compileGates_eval {G₁ G₂ : Type} {lib₁ : Library G₁} {lib₂ : Library G₂}
    {wires maxAux : Nat} (C : LibraryCompilation lib₁ lib₂) (gs : List (Call lib₁ wires))
    (haux : ∀ c ∈ gs, C.aux c.gate ≤ maxAux) (ψ : State wires) :
    eval (compileGates C gs haux) (padState (Nat.le_add_right wires maxAux) ψ) =
      padState (Nat.le_add_right wires maxAux) (eval gs ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons c rest ih =>
    simp only [compileGates, List.attach_cons, List.flatMap_cons, List.flatMap_map, eval_append, eval_cons]
    rw [compileCall_eval C c (haux c List.mem_cons_self) ψ]
    exact ih (fun d hd => haux d (List.mem_cons_of_mem _ hd)) (c.eval ψ)

theorem compileGates_length_le {G₁ G₂ : Type} {lib₁ : Library G₁} {lib₂ : Library G₂}
    {wires maxAux : Nat} (C : LibraryCompilation lib₁ lib₂) (gs : List (Call lib₁ wires))
    (haux : ∀ c ∈ gs, C.aux c.gate ≤ maxAux) (lenBound : Nat)
    (hlen : ∀ c ∈ gs, (C.impl c.gate).length ≤ lenBound) :
    (compileGates C gs haux).length ≤ lenBound * gs.length := by
  unfold compileGates
  have h := flatMap_length_le lenBound (fun x : {c // c ∈ gs} => compileCall C x.1 (haux x.1 x.2))
    gs.attach (fun x _ => by simp only [compileCall, List.length_map]; exact hlen x.1 x.2)
  simpa using h

set_option maxHeartbeats 400000 in
/-- Gate-library compilation preserves state, score, paid rounds, stage count, stage widths,
budgets, and clocks on every `QuantumOracleCircuit.Program`, adding `maxAux` reusable ancillas
and scaling gate count by at most `lenBound`. -/
theorem compileProgram_spec {G₁ G₂ V Ctx : Type} {lib₁ : Library G₁} {lib₂ : Library G₂}
    {wires : Nat} (C : LibraryCompilation lib₁ lib₂) (maxAux lenBound : Nat)
    (p : Program lib₁ V wires)
    (hprep : ∀ c ∈ p.prepare, C.aux c.gate ≤ maxAux)
    (hstages : ∀ s ∈ p.stages, ∀ c ∈ s.gates, C.aux c.gate ≤ maxAux)
    (hlp : ∀ c ∈ p.prepare, (C.impl c.gate).length ≤ lenBound)
    (hls : ∀ s ∈ p.stages, ∀ c ∈ s.gates, (C.impl c.gate).length ≤ lenBound) :
    let cp := compileProgram C maxAux p hprep hstages
    cp.stages.length = p.stages.length ∧
    cp.paidRounds = p.paidRounds ∧
    cp.gateCount ≤ lenBound * p.gateCount ∧
    (∀ (ver : VerifierLibrary V Ctx) (t : Nat),
      (cp.stage t).budget ver = (p.stage t).budget ver ∧
      (cp.stage t).clock ver = (p.stage t).clock ver) ∧
    (∀ (ver : VerifierLibrary V Ctx) (t : Nat) (O : Oracle),
      cp.state ver t O = padState (Nat.le_add_right wires maxAux) (p.state ver t O)) ∧
    (∀ (ver : VerifierLibrary V Ctx) (q : Nat) (O : Oracle),
      cp.score ver q O = p.score ver q O) := by
  let hw : wires ≤ wires + maxAux := Nat.le_add_right _ _
  let cp := compileProgram C maxAux p hprep hstages
  have hsl : cp.stages.length = p.stages.length := by simp [cp, compileProgram]
  have hst_get : ∀ t, (cp.stage t).layout.width = (p.stage t).layout.width ∧
      (cp.stage t).direct = (p.stage t).direct ∧
      (cp.stage t).kind = (p.stage t).kind ∧
      (cp.stage t).layout.addressBits = (p.stage t).layout.addressBits := by
    intro t
    by_cases ht : t < p.stages.length
    · have ht' : t < cp.stages.length := hsl.symm ▸ ht
      simp only [Program.stage]
      rw [List.getElem?_eq_getElem ht, List.getElem?_eq_getElem ht']
      simp only [Option.getD_some, cp, compileProgram, List.getElem_map, List.getElem_attach,
        embedLayout, Stage.direct, and_self]
    · have ht' : ¬ t < cp.stages.length := hsl.symm ▸ ht
      simp only [Program.stage]
      rw [List.getElem?_eq_none (Nat.le_of_not_lt ht), List.getElem?_eq_none (Nat.le_of_not_lt ht')]
      exact ⟨rfl, rfl, rfl, rfl⟩
  have hpr : cp.paidRounds = p.paidRounds := by
    simp only [Program.paidRounds, hsl]
    congr 1; ext t; simp [(hst_get t).1, (hst_get t).2.1]
  have hgc : cp.gateCount ≤ lenBound * p.gateCount := by
    have hs_sum : (cp.stages.map fun s => s.gates.length).sum ≤
        lenBound * (p.stages.map fun s => s.gates.length).sum := by
      have hgen : ∀ (ss : List (Stage lib₁ V wires))
          (ha : ∀ s ∈ ss, ∀ c ∈ s.gates, C.aux c.gate ≤ maxAux)
          (hl : ∀ s ∈ ss, ∀ c ∈ s.gates, (C.impl c.gate).length ≤ lenBound),
          (ss.attach.map fun x => (compileGates C x.1.gates (ha x.1 x.2)).length).sum ≤
            lenBound * (ss.map fun s => s.gates.length).sum := by
        intro ss; induction ss with
        | nil => intros; simp
        | cons s rest ih =>
          intro ha hl
          simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def,
            List.sum_cons, Nat.mul_add]
          exact Nat.add_le_add
            (compileGates_length_le C s.gates (ha s List.mem_cons_self) lenBound (hl s List.mem_cons_self))
            (ih (fun u hu => ha u (List.mem_cons_of_mem _ hu))
              (fun u hu => hl u (List.mem_cons_of_mem _ hu)))
      simpa only [cp, compileProgram, List.map_map, Function.comp_def] using hgen p.stages hstages hls
    simp only [Program.gateCount, Nat.mul_add]
    exact Nat.add_le_add (compileGates_length_le C p.prepare hprep lenBound hlp) hs_sum
  have hbc : ∀ (ver : VerifierLibrary V Ctx) (t : Nat),
      (cp.stage t).budget ver = (p.stage t).budget ver ∧
      (cp.stage t).clock ver = (p.stage t).clock ver := by
    intro ver t; obtain ⟨_, _, hk, ha⟩ := hst_get t
    simp only [Stage.budget, Stage.clock, hk, ha, and_self]
  have hstate : ∀ (ver : VerifierLibrary V Ctx) (t : Nat) (O : Oracle),
      cp.state ver t O = padState hw (p.state ver t O) := by
    intro ver t O; induction t with
    | zero =>
      simp only [Program.state, runPrefix, Program.start, cp, compileProgram]
      rw [← padState_single hw p.input, compileGates_eval C p.prepare hprep]
    | succ t ih =>
      simp only [Program.state, runPrefix] at ih ⊢
      rw [ih]
      by_cases ht : t < p.stages.length
      · have ht' : t < cp.stages.length := hsl.symm ▸ ht
        simp only [Program.stage]
        rw [List.getElem?_eq_getElem ht, List.getElem?_eq_getElem ht']
        simp only [Option.getD_some, cp, compileProgram, List.getElem_map, List.getElem_attach]
        have hor : Stage.applyOracle ver
            (⟨embedLayout hw (p.stages[t]'ht).layout, (p.stages[t]'ht).kind,
              compileGates C (p.stages[t]'ht).gates (hstages _ (List.getElem_mem ht))⟩ : Stage lib₂ V (wires + maxAux)) O
            (padState hw (p.state ver t O)) =
            padState hw ((p.stages[t]'ht).applyOracle ver O (p.state ver t O)) := by
          exact embedLayout_applyOracle hw (p.stages[t]'ht).layout
            (fun a => ((p.stages[t]'ht).question ver a).answer O) (p.state ver t O)
        change eval _ (Stage.applyOracle ver _ O (padState hw (p.state ver t O))) = _
        rw [hor, compileGates_eval]; rfl
      · have ht' : ¬ t < cp.stages.length := hsl.symm ▸ ht
        simp only [Program.stage]
        rw [List.getElem?_eq_none (Nat.le_of_not_lt ht), List.getElem?_eq_none (Nat.le_of_not_lt ht')]
        simp only [Option.getD_none, Stage.empty, eval_nil]
        apply PiLp.ext; intro b
        simp only [Stage.applyOracle, basisRelabel_apply, Equiv.symm_symm]
        have hzero : ∀ {m : Nat} (f : Bits 0 → Bool) (x : Bits m),
            (Layout.mk 0 0 (Nat.zero_le _) (Equiv.refl _)).basis.symm
              (batchFlip f ((Layout.mk 0 0 (Nat.zero_le _) (Equiv.refl _)).basis x)) = x := by
          intro m f x
          apply (Layout.mk 0 0 (Nat.zero_le _) (Equiv.refl _)).basis.injective
          rw [Equiv.apply_symm_apply]
          exact Prod.ext (funext fun i => Fin.elim0 i) (Prod.ext (funext fun i => Fin.elim0 i) rfl)
        change padState hw (p.state ver t O)
          ((Layout.mk 0 0 (Nat.zero_le _) (Equiv.refl _)).basis.symm (batchFlip _ _)) =
          padState hw (WithLp.toLp 2 fun x => p.state ver t O _) b
        rw [hzero]
        have hinner : (WithLp.toLp 2 fun x => p.state ver t O
            ((Layout.mk 0 0 (Nat.zero_le _) (Equiv.refl _)).basis.symm
              (batchFlip (fun a => (LayerQuery.member (decodeAddress a)).answer O)
                ((Layout.mk 0 0 (Nat.zero_le _) (Equiv.refl _)).basis x)))) = p.state ver t O := by
          apply PiLp.ext; intro x; exact congrArg (p.state ver t O) (hzero _ x)
        exact congrFun (congrArg WithLp.ofLp (congrArg (padState hw) hinner)) b |>.symm
  refine ⟨hsl, hpr, hgc, hbc, hstate, fun ver q O => ?_⟩
  unfold Program.score
  rw [show (compileProgram C maxAux p hprep hstages).stages.length = p.stages.length from hsl,
      show (compileProgram C maxAux p hprep hstages).state ver p.stages.length O =
        padState hw (p.state ver p.stages.length O) from hstate ver p.stages.length O]
  exact eventProbability_padState_read hw p.output (orderedLayerLabel q O) _

set_option maxHeartbeats 400000 in
/-- Gate-library compilation preserves rounds, schedule, total queries, state, and success
probability on every `GateQueryProgram`, with `totalWires = wires + maxAux` and
`gateCount ≤ lenBound * p.gateCount`. -/
theorem compileGateQueryProgram_spec {G₁ G₂ Addr : Type} {lib₁ : Library G₁} {lib₂ : Library G₂}
    {wires : Nat} (C : LibraryCompilation lib₁ lib₂) (maxAux lenBound : Nat)
    (p : GateQueryProgram lib₁ Addr wires)
    (hprep : ∀ c ∈ p.prepare, C.aux c.gate ≤ maxAux)
    (hstages : ∀ s ∈ p.stages, ∀ c ∈ s.gates, C.aux c.gate ≤ maxAux)
    (hlp : ∀ c ∈ p.prepare, (C.impl c.gate).length ≤ lenBound)
    (hls : ∀ s ∈ p.stages, ∀ c ∈ s.gates, (C.impl c.gate).length ≤ lenBound) :
    let cp := compileGateQueryProgram C maxAux p hprep hstages
    cp.totalWires = wires + maxAux ∧
    cp.rounds = p.rounds ∧
    cp.schedule = p.schedule ∧
    cp.totalQueries = p.totalQueries ∧
    cp.gateCount ≤ lenBound * p.gateCount ∧
    (∀ f : Addr → Bool, cp.state f = padState (Nat.le_add_right wires maxAux) (p.state f)) ∧
    (∀ (f : Addr → Bool) (goal : Bool), cp.successProb f goal = p.successProb f goal) := by
  let hw : wires ≤ wires + maxAux := Nat.le_add_right _ _
  let cp := compileGateQueryProgram C maxAux p hprep hstages
  have hsc : cp.schedule = p.schedule := by
    simp [cp, compileGateQueryProgram, GateQueryProgram.schedule, embedLayout]
  have hgc : cp.gateCount ≤ lenBound * p.gateCount := by
    have hgen : ∀ (ss : List (GateStage lib₁ Addr wires))
        (ha : ∀ s ∈ ss, ∀ c ∈ s.gates, C.aux c.gate ≤ maxAux)
        (hl : ∀ s ∈ ss, ∀ c ∈ s.gates, (C.impl c.gate).length ≤ lenBound),
        (ss.attach.map fun x => (compileGates C x.1.gates (ha x.1 x.2)).length).sum ≤
          lenBound * (ss.map fun s => s.gates.length).sum := by
      intro ss; induction ss with
      | nil => intros; simp
      | cons s rest ih =>
        intro ha hl
        simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def,
          List.sum_cons, Nat.mul_add]
        exact Nat.add_le_add
          (compileGates_length_le C s.gates (ha s List.mem_cons_self) lenBound (hl s List.mem_cons_self))
          (ih (fun u hu => ha u (List.mem_cons_of_mem _ hu))
            (fun u hu => hl u (List.mem_cons_of_mem _ hu)))
    simp only [GateQueryProgram.gateCount, cp, compileGateQueryProgram, List.map_map,
      Function.comp_def, Nat.mul_add]
    exact Nat.add_le_add (compileGates_length_le C p.prepare hprep lenBound hlp)
      (hgen p.stages hstages hls)
  have hstate : ∀ f : Addr → Bool, cp.state f = padState hw (p.state f) := by
    intro f
    have hfold : ∀ (ss : List (GateStage lib₁ Addr wires))
        (ha : ∀ s ∈ ss, ∀ c ∈ s.gates, C.aux c.gate ≤ maxAux) (x : State wires),
        runStages (ss.attach.map fun x => ⟨embedLayout hw x.1.layout, x.1.decode,
            compileGates C x.1.gates (ha x.1 x.2)⟩) f (padState hw x) =
          padState hw (runStages ss f x) := by
      intro ss; induction ss with
      | nil => intros; rfl
      | cons s rest ih =>
        intro ha x
        simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def,
          runStages, List.foldl_cons] at ih ⊢
        have hor : GateStage.applyOracle ⟨embedLayout hw s.layout, s.decode,
              compileGates C s.gates (ha s List.mem_cons_self)⟩ f (padState hw x) =
            padState hw (s.applyOracle f x) :=
          embedLayout_applyOracle hw s.layout (f ∘ s.decode) x
        rw [hor, compileGates_eval]
        exact ih (fun u hu => ha u (List.mem_cons_of_mem _ hu)) _
    unfold GateQueryProgram.state GateQueryProgram.start
    dsimp only [cp, compileGateQueryProgram]
    rw [← padState_single hw p.input, compileGates_eval C p.prepare hprep]
    exact hfold p.stages hstages _
  refine ⟨rfl, by simp [compileGateQueryProgram, GateQueryProgram.rounds], hsc,
    by unfold GateQueryProgram.totalQueries; rw [hsc], hgc, hstate, fun f goal => ?_⟩
  unfold GateQueryProgram.successProb
  rw [show (compileGateQueryProgram C maxAux p hprep hstages).state f = padState hw (p.state f) from hstate f]
  exact eventProbability_padState_read hw p.output goal _

private theorem eval_full_call {G : Type} {lib : Library G} {k : Nat} (g : G)
    (har : lib.arity g = k) (ψ : State k) (b : Bits k) :
    (Call.mk (library := lib) g (Equiv.refl (Fin k)) har.le).eval ψ b =
      lib.action g (WithLp.toLp 2 fun u => ψ (u ∘ (finCongr har).symm))
        (b ∘ finCongr har) := by
  subst har
  simp only [Call.eval, blockAction, basisRelabel_apply, Equiv.symm_symm]
  have hf : (wireLayout le_rfl (Equiv.refl (Fin (lib.arity g))) b).1 = b ∘ finCongr rfl := by
    funext i; rw [wireLayout_fst]; rfl
  have hs : slice (basisRelabel (wireLayout le_rfl (Equiv.refl (Fin (lib.arity g)))) ψ)
      (wireLayout le_rfl (Equiv.refl (Fin (lib.arity g))) b).2 =
      WithLp.toLp 2 fun u => ψ (u ∘ (finCongr rfl).symm) := by
    apply PiLp.ext; intro u
    change ψ ((wireLayout le_rfl (Equiv.refl (Fin (lib.arity g)))).symm (u, _)) = ψ (u ∘ (finCongr rfl).symm)
    apply congrArg ψ; funext i
    exact wireLayout_symm_of_lt le_rfl (Equiv.refl _) u _ i
  exact congrArg₂ (fun x u => (lib.action g x : State (lib.arity g)) u) hs hf

/-- Combine two library compilations targeting the same library `lib` into one from `sumLib`. -/
def sumLibCompile {G₁ G₂ G : Type} {lib₁ : Library G₁} {lib₂ : Library G₂} {lib : Library G}
    (C₁ : LibraryCompilation lib₁ lib) (C₂ : LibraryCompilation lib₂ lib) :
    LibraryCompilation (sumLib lib₁ lib₂) lib where
  aux := Sum.elim C₁.aux C₂.aux
  impl
    | .inl g => C₁.impl g
    | .inr g => C₂.impl g
  exact
    | .inl g, ψ => C₁.exact g ψ
    | .inr g, ψ => C₂.exact g ψ

/-- Identity compilation `lib → lib` with `0` ancillas and `1` gate per call. -/
def idCompilation {G : Type} (lib : Library G) : LibraryCompilation lib lib where
  aux _ := 0
  impl g := [⟨g, Equiv.refl _, le_rfl⟩]
  exact g ψ := by
    apply PiLp.ext; intro b
    simp only [eval_cons, eval_nil, padState_apply]
    have hcl : ∀ c : Bits (lib.arity g + 0), CleanAbove (m := lib.arity g) c :=
      fun c i hi => by have := i.isLt; omega
    simp only [hcl, decide_true, ite_true]
    exact (eval_full_call g rfl (padState (Nat.le_add_right _ 0) ψ) b).trans
      (congrArg (fun x => (lib.action g x : State (lib.arity g)) (b ∘ finCongr rfl))
        (PiLp.ext fun u => by simp [padState_apply, hcl]; exact congrArg ψ (funext fun _ => rfl)))

/-- Collapse `sumLib lib lib` back to `lib` with `0` ancillas and `1` gate per call. -/
def collapseSumLib {G : Type} (lib : Library G) : LibraryCompilation (sumLib lib lib) lib :=
  sumLibCompile (idCompilation lib) (idCompilation lib)

/-- Collapse `sumLib elementaryLib elementaryLib` to `elementaryLib` (0 ancillas, 1 gate/call). -/
noncomputable def collapseSumElementary :
    LibraryCompilation (sumLib elementaryLib elementaryLib) elementaryLib :=
  collapseSumLib elementaryLib

/-- Embed any `Library G` into `allUnitaryLib` with `0` ancillas and `1` gate per call. -/
def toAllUnitary {G : Type} (lib : Library G) : LibraryCompilation lib allUnitaryLib where
  aux _ := 0
  impl g := [⟨⟨lib.arity g, lib.action g⟩, Equiv.refl _, le_rfl⟩]
  exact g ψ := by
    apply PiLp.ext; intro b
    simp only [eval_cons, eval_nil, padState_apply]
    have hcl : ∀ c : Bits (lib.arity g + 0), CleanAbove (m := lib.arity g) c :=
      fun c i hi => by have := i.isLt; omega
    simp only [hcl, decide_true, ite_true]
    exact (eval_full_call (lib := allUnitaryLib) ⟨lib.arity g, lib.action g⟩ rfl
      (padState (Nat.le_add_right _ 0) ψ) b).trans
      (congrArg (fun x => (lib.action g x : State (lib.arity g)) (b ∘ finCongr rfl))
        (PiLp.ext fun u =>
          let u' : Bits (lib.arity g + 0) := fun i => u ⟨i.val, i.isLt⟩
          show padState (Nat.le_add_right (lib.arity g) 0) ψ u' = ψ (u ∘ (finCongr rfl).symm) from
            padState_of_clean (Nat.le_add_right (lib.arity g) 0) ψ (hcl u')))

/-- Embed `elementaryLib` into `allUnitaryLib` (0 ancillas, 1 gate/call). -/
noncomputable def elementaryToAllUnitary : LibraryCompilation elementaryLib allUnitaryLib :=
  toAllUnitary elementaryLib

/-- UQ1/UQ2/UQ3/UQ5 gate-count-from-unitary-compilation bridge: given any `GateQueryProgram` over
`allUnitaryLib` (e.g. realizing the UQ2 spectral, UQ3 cosecant, or UQ5 Gram SDP optimum) and any
library `lib` together with exact implementations of the program's finite set of gates using at most
`auxBound` ancillas and `lenBound` gates each, compile it into a `GateQueryProgram lib` preserving
exact rounds, schedule, and success probability with explicit wire and gate-count bounds. -/
theorem uq_gate_compile_attainability {G Addr : Type} (lib : Library G) {wires : Nat}
    (p : GateQueryProgram allUnitaryLib Addr wires)
    (auxBound lenBound : Nat)
    (C : LibraryCompilation allUnitaryLib lib)
    (haux_p : ∀ c ∈ p.prepare, C.aux c.gate ≤ auxBound)
    (haux_s : ∀ s ∈ p.stages, ∀ c ∈ s.gates, C.aux c.gate ≤ auxBound)
    (hlen_p : ∀ c ∈ p.prepare, (C.impl c.gate).length ≤ lenBound)
    (hlen_s : ∀ s ∈ p.stages, ∀ c ∈ s.gates, (C.impl c.gate).length ≤ lenBound) :
    ∃ q : GateQueryProgram lib Addr (wires + auxBound),
      q.rounds = p.rounds ∧
      q.schedule = p.schedule ∧
      q.totalQueries = p.totalQueries ∧
      q.gateCount ≤ lenBound * p.gateCount ∧
      ∀ (f : Addr → Bool) (goal : Bool), q.successProb f goal = p.successProb f goal := by
  obtain ⟨_, hr, hsc, htq, hgc, _, hsp⟩ :=
    compileGateQueryProgram_spec C auxBound lenBound p haux_p haux_s hlen_p hlen_s
  exact ⟨compileGateQueryProgram C auxBound p haux_p haux_s, hr, hsc, htq, hgc, hsp⟩

/-- Corollary: any `GateAchieves allUnitaryLib` transfers to `lib` under a `LibraryCompilation`. -/
theorem uq_gateAchieves_compile {G S Addr : Type} {lib : Library G}
    {ans : S → Addr → Bool} {label : S → Bool} {width : Nat → Nat} {r : Nat} {rate : ℝ}
    (C : LibraryCompilation allUnitaryLib lib)
    (h : GateAchieves allUnitaryLib ans label width r rate) :
    GateAchieves lib ans label width r rate := by
  obtain ⟨wires, p, hr, hw, hs⟩ := h
  obtain ⟨hp, hst⟩ := gateProgramMaxAux_le C p
  let maxLen := max ((p.prepare.map fun c => (C.impl c.gate).length).foldr max 0)
    ((p.stages.map fun s => (s.gates.map fun c => (C.impl c.gate).length).foldr max 0).foldr max 0)
  have hlp : ∀ c ∈ p.prepare, (C.impl c.gate).length ≤ maxLen := fun c hc =>
    (foldr_max_le (p.prepare.map fun c => (C.impl c.gate).length) (C.impl c.gate).length
      (List.mem_map.mpr ⟨c, hc, rfl⟩)).trans (le_max_left _ _)
  have hls : ∀ s ∈ p.stages, ∀ c ∈ s.gates, (C.impl c.gate).length ≤ maxLen := fun s hs' c hc =>
    (foldr_max_le (s.gates.map fun c => (C.impl c.gate).length) (C.impl c.gate).length
      (List.mem_map.mpr ⟨c, hc, rfl⟩)).trans
      ((foldr_max_le (p.stages.map fun s => (s.gates.map fun c => (C.impl c.gate).length).foldr max 0) _
        (List.mem_map.mpr ⟨s, hs', rfl⟩)).trans (le_max_right _ _))
  obtain ⟨q, hqr, hqsc, _, _, hqsp⟩ :=
    uq_gate_compile_attainability lib p (gateProgramMaxAux C p) maxLen C hp hst hlp hls
  refine ⟨wires + gateProgramMaxAux C p, q, hqr.trans hr, fun t ht => ?_, fun s => ?_⟩
  · have h1 := congrArg (fun l => (l[t]?).getD 0) hqsc
    simp only [GateQueryProgram.schedule, List.getElem?_map, GateQueryProgram.widthAt] at h1 ⊢
    exact h1.trans (hw t ht)
  · rw [hqsp]; exact hs s

end GateLibraryCompilation

section UniformGateCompilation

theorem readCircuit_compileCircuitCode {G₁ G₂ V : Type} [Encodable G₁] [Encodable G₂] [Encodable V]
    {lib₁ : Library G₁} {lib₂ : Library G₂} (C : UniformLibraryCompilation lib₁ lib₂)
    {raw : CircuitCode} {wires : Nat} {p : Program lib₁ V wires}
    (hp : readCircuit lib₁ raw = some ⟨wires, p⟩) :
    ∃ cp : Program lib₂ V (wires + C.auxBound),
      readCircuit lib₂ (compileCircuitCode C.arityOf C.codeMap C.auxBound raw) =
        some ⟨wires + C.auxBound, cp⟩ ∧
      cp.stages.length = p.stages.length ∧
      cp.paidRounds = p.paidRounds ∧
      cp.gateCount ≤ C.lenBound * p.gateCount ∧
      (∀ (Ctx : Type) (ver : VerifierLibrary V Ctx) (t : Nat),
        (cp.stage t).budget ver = (p.stage t).budget ver ∧
        (cp.stage t).clock ver = (p.stage t).clock ver) ∧
      (∀ (Ctx : Type) (ver : VerifierLibrary V Ctx) (q : Nat) (O : Oracle),
        cp.score ver q O = p.score ver q O) := by
  rcases raw with ⟨rw', input, prepare, stages, output⟩
  simp only [readCircuit] at hp
  split at hp
  · rename_i hlen_in
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
    rcases hp with ⟨before, hbef, blocks, hblk, out, hout, hpair⟩
    have hrw : rw' = wires := congrArg Sigma.fst hpair
    subst hrw
    have hp_eq : ⟨fun i => input[i.val]'(by rw [hlen_in]; exact i.isLt), before, blocks, out⟩ = p :=
      eq_of_heq (Sigma.mk.inj hpair).2
    subst hp_eq
    let wires' := rw' + C.auxBound
    have hw : rw' ≤ wires' := Nat.le_add_right _ _
    let expandGate (gc : GateCode) : List GateCode :=
      match C.arityOf gc.1, C.codeMap gc.1 with
      | some k, some implCodes =>
        let slots := (List.range k).map (evalWireCode gc.2) ++
          (List.range C.auxBound).map (rw' + ·)
        let routeSwaps := placeListSwapsAux wires' 0 slots
        implCodes.map fun (p : GateCode) => match p with | (sym, sw) => (sym, sw ++ routeSwaps)
      | _, _ => []
    have hexpand_one : ∀ (gc : GateCode) (c : Call lib₁ rw'), readGate lib₁ rw' gc = some c →
        ∃ cs : List (Call lib₂ wires'),
          (expandGate gc).mapM (readGate lib₂ wires') = some cs ∧
          cs.length ≤ C.lenBound ∧
          ∀ ψ : State rw', eval cs (padState hw ψ) = padState hw (c.eval ψ) := by
      intro gc c hgc
      simp only [readGate, bind, Option.bind_eq_some_iff] at hgc
      rcases hgc with ⟨g, hg, ord, hord, hrest⟩
      split at hrest
      · rename_i hfit_c
        simp only [Option.some.injEq] at hrest; subst hrest
        let k := lib₁.arity g
        let a := C.aux g
        have har := C.arity_spec gc.1 g hg
        obtain ⟨implCodes, hcm, himpl⟩ := C.codeMap_spec gc.1 g hg
        have ha_le : a ≤ C.auxBound := C.aux_le g
        have hkb : k + C.auxBound ≤ wires' := Nat.add_le_add hfit_c le_rfl
        have hka : k + a ≤ wires' := Nat.add_le_add hfit_c ha_le
        let slotFn : Fin (k + C.auxBound) → Fin wires' := fun i =>
          if hi : i.val < k then
            ⟨(ord ⟨i.val, lt_of_lt_of_le hi hfit_c⟩).val, lt_of_lt_of_le (ord _).isLt hw⟩
          else ⟨rw' + (i.val - k), by omega⟩
        have hslot_inj : Function.Injective slotFn := by
          intro i j hij; dsimp only [slotFn] at hij
          by_cases hi : i.val < k <;> by_cases hj : j.val < k
          · simp only [hi, hj, dite_true] at hij
            exact Fin.ext (congrArg (Fin.val (n := rw')) (ord.injective (Fin.ext (congrArg (Fin.val (n := wires')) hij))))
          · simp only [hi, hj, dite_true, dite_false] at hij
            have hv := congrArg (Fin.val (n := wires')) hij; dsimp at hv
            have := (ord ⟨i.val, lt_of_lt_of_le hi hfit_c⟩).isLt; omega
          · simp only [hi, hj, dite_true, dite_false] at hij
            have hv := congrArg (Fin.val (n := wires')) hij; dsimp at hv
            have := (ord ⟨j.val, lt_of_lt_of_le hj hfit_c⟩).isLt; omega
          · simp only [hi, hj, dite_false] at hij
            have hv := congrArg (Fin.val (n := wires')) hij; dsimp at hv; exact Fin.ext (by omega)
        have hslots_eq : (List.range k).map (evalWireCode gc.2) ++
            (List.range C.auxBound).map (rw' + ·) = List.ofFn (fun i => (slotFn i).val) := by
          apply List.ext_getElem
          · simp
          · intro idx h1 h2
            simp only [List.length_ofFn] at h2
            rw [List.getElem_ofFn]
            by_cases hi : idx < k
            · rw [List.getElem_append_left (by simp [hi]), List.getElem_map, List.getElem_range]
              dsimp only [slotFn]; rw [dite_eq_left hi]
              exact evalWireCode_eq gc.2 ord hord idx (lt_of_lt_of_le hi hfit_c)
            · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range]
              simp only [List.length_map, List.length_range, slotFn, dite_eq_right hi]
        have hroute_sw : placeListSwapsAux wires' 0
            ((List.range k).map (evalWireCode gc.2) ++ (List.range C.auxBound).map (rw' + ·)) =
            placeSwaps slotFn := by
          rw [hslots_eq]; exact placeListSwapsAux_eq 0 slotFn
        let route := placePerm slotFn
        have hread_route : readOrder wires' (placeSwaps slotFn) = some route :=
          readOrder_placeSwaps slotFn hkb hslot_inj
        have hmap_impl : ∀ (ics : List GateCode) (ds : List (Call lib₂ (k + a))),
            ics.mapM (readGate lib₂ (k + a)) = some ds →
            (ics.map fun p => (p.1, p.2 ++ placeSwaps slotFn)).mapM (readGate lib₂ wires') =
              some (ds.map fun d => ⟨d.gate, (embedPerm hka d.order).trans route, d.fits.trans hka⟩) := by
          intro ics; induction ics with
          | nil =>
            intro ds hds; simp only [List.mapM_nil, pure, Option.some.injEq] at hds; subst hds; rfl
          | cons ic rest ih =>
            intro ds hds
            simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hds
            rcases hds with ⟨d, hd, ds', hds', rfl⟩
            simp only [readGate, bind, Option.bind_eq_some_iff] at hd
            rcases hd with ⟨g₂, hg₂, ord₂, hord₂, hdr⟩
            split at hdr
            · rename_i hfit₂; simp only [Option.some.injEq] at hdr; subst hdr
              have hro : readOrder wires' (ic.2 ++ placeSwaps slotFn) =
                  some ((embedPerm hka ord₂).trans route) :=
                readOrder_append _ _ _ _ (readOrder_embed hka ic.2 ord₂ hord₂) hread_route
              simp only [List.map_cons, List.mapM_cons, readGate, hg₂, hro, hfit₂.trans hka,
                dite_true, ih ds' hds', bind, Option.bind_some, pure]
            · cases hdr
        refine ⟨(C.impl g).map fun d => ⟨d.gate, (embedPerm hka d.order).trans route, d.fits.trans hka⟩,
          ?_, by simp only [List.length_map]; exact C.len_le g, fun ψ => ?_⟩
        · dsimp only [expandGate]; rw [har, hcm]; dsimp only
          change ((implCodes.map fun p => (p.1, p.2 ++ placeListSwapsAux wires' 0
            ((List.range k).map (evalWireCode gc.2) ++ (List.range C.auxBound).map (rw' + ·))))).mapM (readGate lib₂ wires') = _
          rw [hroute_sw]
          exact hmap_impl implCodes (C.impl g) himpl
        · refine eval_compiled_call_perm C.toLibraryCompilation ⟨g, ord, hfit_c⟩ hw hka route
            (fun i => ?_) (fun j => ?_) ψ
          · have h := placePerm_apply slotFn hkb hslot_inj
              ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
            exact h.trans (by dsimp only [slotFn]; rw [dite_eq_left i.isLt])
          · have hj_lt : k + j.val < k + C.auxBound := Nat.add_lt_add_left (lt_of_lt_of_le j.isLt ha_le) k
            have h := placePerm_apply slotFn hkb hslot_inj ⟨k + j.val, hj_lt⟩
            have hnot : ¬ k + j.val < k := by omega
            have heq : route ⟨k + j.val, lt_of_lt_of_le hj_lt hkb⟩ = ⟨rw' + (k + j.val - k), by omega⟩ :=
              h.trans (by dsimp only [slotFn]; rw [dite_eq_right hnot])
            change rw' ≤ (route ⟨k + j.val, _⟩).val
            rw [heq]; dsimp; omega
      · cases hrest
    have hexpand_list : ∀ (gcs : List GateCode) (cs : List (Call lib₁ rw')),
        gcs.mapM (readGate lib₁ rw') = some cs →
        ∃ cs' : List (Call lib₂ wires'),
          (gcs.flatMap expandGate).mapM (readGate lib₂ wires') = some cs' ∧
          cs'.length ≤ C.lenBound * cs.length ∧
          ∀ ψ : State rw', eval cs' (padState hw ψ) = padState hw (eval cs ψ) := by
      intro gcs; induction gcs with
      | nil =>
        intro cs hcs; simp only [List.mapM_nil, pure, Option.some.injEq] at hcs; subst hcs
        exact ⟨[], rfl, by simp, fun _ => rfl⟩
      | cons gc rest ih =>
        intro cs hcs
        simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hcs
        rcases hcs with ⟨c, hc, cs', hcs', rfl⟩
        obtain ⟨a1, ha1, hl1, he1⟩ := hexpand_one gc c hc
        obtain ⟨a2, ha2, hl2, he2⟩ := ih cs' hcs'
        refine ⟨a1 ++ a2, mapM_append _ _ _ _ _ ha1 ha2, ?_, fun ψ => ?_⟩
        · simp only [List.length_append, List.length_cons, Nat.mul_succ]; omega
        · rw [eval_append, he1 ψ, he2 (c.eval ψ)]; rfl
    have hexpand_stages : ∀ (bcs : List BatchCode) (sts : List (Stage lib₁ V rw')),
        bcs.mapM (readBatch lib₁ rw') = some sts →
        ∃ sts' : List (Stage lib₂ V wires'),
          (bcs.map fun (wd, ab, pl, kind, gs) => (wd, ab, pl, kind, gs.flatMap expandGate)).mapM
              (readBatch lib₂ wires') = some sts' ∧
          sts'.length = sts.length ∧
          (sts'.map fun s => s.gates.length).sum ≤ C.lenBound * (sts.map fun s => s.gates.length).sum ∧
          (∀ t (ht : t < sts.length),
            let s := sts[t]'ht
            ∃ s', sts'[t]? = some s' ∧ s'.layout = embedLayout hw s.layout ∧ s'.kind = s.kind ∧
              ∀ ψ : State rw', eval s'.gates (padState hw ψ) = padState hw (eval s.gates ψ)) := by
      intro bcs; induction bcs with
      | nil =>
        intro sts hsts; simp only [List.mapM_nil, pure, Option.some.injEq] at hsts; subst hsts
        exact ⟨[], rfl, rfl, by simp, fun _ ht => by simp at ht⟩
      | cons bc rest ih =>
        intro sts hsts
        rcases bc with ⟨wd, ab, pl, kind, gs⟩
        simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hsts
        rcases hsts with ⟨s, hs, sts', hsts', rfl⟩
        simp only [readBatch] at hs
        split at hs
        · rename_i hfit_s
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
          rcases hs with ⟨ord, hord, kd, hkd, cs, hcs, rfl⟩
          obtain ⟨cs', hcs', hlc, hec⟩ := hexpand_list gs cs hcs
          obtain ⟨rest', hrest', hlr, hsr, hgetr⟩ := ih sts' hsts'
          let s' : Stage lib₂ V wires' := ⟨embedLayout hw ⟨wd, ab, hfit_s, ord⟩, kd, cs'⟩
          have hrb : readBatch lib₂ wires' (wd, ab, pl, kind, gs.flatMap expandGate) = some s' := by
            simp only [readBatch, hfit_s.trans hw, dite_true, readOrder_embed hw pl ord hord, hkd, hcs',
              bind, Option.bind_some, pure]; rfl
          refine ⟨s' :: rest', by simp only [List.map_cons, List.mapM_cons, hrb, hrest',
              bind, Option.bind_some, pure],
            by simp [hlr], by simp only [List.map_cons, List.sum_cons, Nat.mul_add]; exact Nat.add_le_add hlc hsr,
            fun t ht => ?_⟩
          cases t with
          | zero => exact ⟨s', rfl, rfl, rfl, hec⟩
          | succ t => exact hgetr t (Nat.lt_of_succ_lt_succ ht)
        · cases hs
    obtain ⟨bef', hbef', hlb, heb⟩ := hexpand_list prepare before hbef
    obtain ⟨blk', hblk', hsl, hls, hget⟩ := hexpand_stages stages blocks hblk
    have hlen_in' : (input ++ List.replicate C.auxBound false).length = wires' := by
      simp [wires', hlen_in]
    have hout' : readOutput wires' output = some (out.map fun i => ⟨i.val, lt_of_lt_of_le i.isLt hw⟩) := by
      cases output with
      | none => simp [readOutput] at hout; subst hout; rfl
      | some i =>
        simp only [readOutput] at hout ⊢
        split at hout
        · rename_i hi; simp only [Option.some.injEq] at hout; subst hout
          simp [lt_of_lt_of_le hi hw]
        · cases hout
    let cp : Program lib₂ V wires' :=
      ⟨fun i => (input ++ List.replicate C.auxBound false)[i.val]'(by rw [hlen_in']; exact i.isLt),
        bef', blk', out.map fun i => ⟨i.val, lt_of_lt_of_le i.isLt hw⟩⟩
    have hin_eq : cp.input = padBits (fun i : Fin rw' => input[i.val]'(by rw [hlen_in]; exact i.isLt)) := by
      funext i; dsimp only [cp, padBits]
      by_cases hi : i.val < rw'
      · simp [hi, List.getElem_append_left (by omega : i.val < input.length)]
      · simp [hi, List.getElem_append_right (by omega : input.length ≤ i.val)]
    have hread_cp : readCircuit lib₂ (compileCircuitCode C.arityOf C.codeMap C.auxBound
        (rw', input, prepare, stages, output)) = some ⟨wires', cp⟩ := by
      dsimp only [compileCircuitCode, readCircuit]
      rw [dite_eq_left hlen_in']
      change Option.bind ((prepare.flatMap expandGate).mapM (readGate lib₂ wires'))
        (fun b => Option.bind ((stages.map fun (wd, ab, pl, kind, gs) =>
            (wd, ab, pl, kind, gs.flatMap expandGate)).mapM (readBatch lib₂ wires'))
          (fun bl => Option.bind (readOutput wires' output)
            (fun rd => (some ⟨wires', Program.mk cp.input b bl rd⟩ :
              Option (Σ w, Program lib₂ V w))))) = some ⟨wires', cp⟩
      rw [hbef', Option.bind_some, hblk', Option.bind_some, hout', Option.bind_some]
    let p₀ : Program lib₁ V rw' :=
      ⟨fun i => input[i.val]'(by rw [hlen_in]; exact i.isLt), before, blocks, out⟩
    have hst_info : ∀ t, (cp.stage t).layout.width = (p₀.stage t).layout.width ∧
        (cp.stage t).kind = (p₀.stage t).kind ∧
        (cp.stage t).layout.addressBits = (p₀.stage t).layout.addressBits := by
      intro t; by_cases ht : t < blocks.length
      · obtain ⟨s', hs', hl', hk', _⟩ := hget t ht
        have ht1 : p₀.stages[t]? = some (blocks[t]'ht) := List.getElem?_eq_getElem ht
        simp only [Program.stage, cp, hs', ht1, Option.getD_some, hl', hk', embedLayout, and_self]
      · have ht1 : blocks[t]? = none := List.getElem?_eq_none (Nat.le_of_not_lt ht)
        have ht2 : blk'[t]? = none := List.getElem?_eq_none (hsl.symm ▸ Nat.le_of_not_lt ht)
        simp only [Program.stage, cp, p₀, ht1, ht2, Option.getD_none, Stage.empty, and_self]
    have hpr : cp.paidRounds = p₀.paidRounds := by
      unfold Program.paidRounds
      rw [show cp.stages.length = p₀.stages.length from hsl]
      congr 1; ext t; rw [Finset.mem_filter, Finset.mem_filter]
      obtain ⟨hw', hk', _⟩ := hst_info t; simp only [Stage.direct, hw', hk']
    have hgc : cp.gateCount ≤ C.lenBound * p₀.gateCount := by
      simp only [Program.gateCount, cp, p₀, Nat.mul_add]; exact Nat.add_le_add hlb hls
    have hstate : ∀ (Ctx : Type) (ver : VerifierLibrary V Ctx) (t : Nat) (ht : t ≤ blocks.length) (O : Oracle),
        cp.state ver t O = padState hw (p₀.state ver t O) := by
      intro Ctx ver t ht O; induction t with
      | zero =>
        simp only [Program.state, runPrefix, Program.start, hin_eq, ← padState_single hw]
        exact heb _
      | succ t ih =>
        have hlt : t < blocks.length := ht
        obtain ⟨s', hs', hl', hk', hev'⟩ := hget t hlt
        simp only [Program.state, runPrefix] at ih ⊢
        rw [ih hlt.le]
        have hc_st : cp.stage t = s' := by simp [Program.stage, cp, hs']
        have hp_st : p₀.stage t = blocks[t]'hlt := by simp [Program.stage, p₀, List.getElem?_eq_getElem hlt]
        rw [hc_st, hp_st]
        have hor : s'.applyOracle ver O (padState hw (p₀.state ver t O)) =
            padState hw ((blocks[t]'hlt).applyOracle ver O (p₀.state ver t O)) := by
          cases s' with | mk lay' kd' gs' =>
            cases hl'; cases hk'
            exact embedLayout_applyOracle hw (blocks[t]'hlt).layout
              (fun a => ((blocks[t]'hlt).question ver a).answer O) _
        change eval s'.gates (s'.applyOracle ver O (padState hw (p₀.state ver t O))) =
          padState hw (eval (blocks[t]'hlt).gates ((blocks[t]'hlt).applyOracle ver O (p₀.state ver t O)))
        rw [hor, hev']
    refine ⟨cp, hread_cp, hsl, hpr, hgc, fun Ctx ver t => ?_, fun Ctx ver q O => ?_⟩
    · obtain ⟨_, hk', ha'⟩ := hst_info t
      change Stage.budget ver (cp.stage t) = Stage.budget ver (p₀.stage t) ∧
        Stage.clock ver (cp.stage t) = Stage.clock ver (p₀.stage t)
      simp [Stage.budget, Stage.clock, hk', ha']
    · unfold Program.score
      rw [show cp.stages.length = blocks.length from hsl,
          show p₀.stages.length = blocks.length from rfl,
          hstate Ctx ver blocks.length le_rfl O]
      exact eventProbability_padState_read hw out (orderedLayerLabel q O) _
  · cases hp

/-- Computable `List.map` combinator (reused across uniform circuit translators). -/
theorem computable_list_map {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → β → γ} (hf : Computable f) (hg : Computable₂ g) :
    Computable (fun a => (f a).map (g a)) := by
  have hhd : Primrec (List.head? : List β → Option β) := Primrec.list_head?
  have htl : Primrec (List.tail : List β → List β) := Primrec.list_tail
  have hstep : Computable (fun p : α × (List γ × List β) =>
      Option.casesOn (motive := fun _ => List γ × List β) p.2.2.head? p.2
        (fun b => (p.2.1 ++ [g p.1 b], p.2.2.tail))) :=
    Computable.option_casesOn (hhd.to_comp.comp (Computable.snd.comp Computable.snd))
      Computable.snd
      ((Primrec.list_append.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
          (Primrec.list_cons.to_comp.comp (hg.comp (Computable.fst.comp Computable.fst) Computable.snd)
            (Computable.const []))).pair
        (htl.to_comp.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))).to₂
  let step (a : α) (st : List γ × List β) : List γ × List β :=
    match st.2 with | [] => st | b :: rest => (st.1 ++ [g a b], rest)
  have hiter : Computable (fun a : α =>
      (Nat.rec (motive := fun _ => List γ × List β) ([], f a) (fun _ acc => step a acc) (f a).length).1) := by
    have hstp : Computable (fun p : α × (Nat × (List γ × List β)) => step p.1 p.2.2) :=
      (hstep.comp (Computable.fst.pair (Computable.snd.comp Computable.snd))).of_eq fun p => by
        rcases p with ⟨a, _, acc, xs⟩; cases xs <;> rfl
    exact Computable.fst.comp (Computable.nat_rec (Primrec.list_length.to_comp.comp hf)
      ((Computable.const []).pair hf) hstp.to₂)
  refine hiter.of_eq fun a => ?_
  have hgen : ∀ (xs : List β) (acc : List γ),
      (Nat.rec (motive := fun _ => List γ × List β) (acc, xs) (fun _ st => step a st) xs.length).1 =
        acc ++ xs.map (g a) := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons b rest ih =>
      intro acc
      have hsh : ∀ (n : Nat) (init : List γ × List β),
          Nat.rec (motive := fun _ => List γ × List β) init (fun _ st => step a st) (n + 1) =
          Nat.rec (motive := fun _ => List γ × List β) (step a init) (fun _ st => step a st) n := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n ihn => intro init; exact congrArg (step a) (ihn init)
      rw [List.length_cons, hsh rest.length (acc, b :: rest)]
      simpa [step, List.append_assoc] using ih (acc ++ [g a b])
  simpa using hgen (f a) []

set_option maxHeartbeats 400000 in
theorem computable_compileCircuitCode (arityOf : Nat → Option Nat)
    (codeMap : Nat → Option (List GateCode)) (auxBound : Nat)
    (ha : Computable arityOf) (hc : Computable codeMap) :
    Computable (compileCircuitCode arityOf codeMap auxBound) := by
  have hbody : Primrec (fun x : (((Nat × Nat) × GateCode) × Nat) × List GateCode =>
      let slots := (List.range x.1.2).map (evalWireCode x.1.1.2.2) ++
        (List.range auxBound).map (x.1.1.1.1 + ·)
      let routeSwaps := placeListSwapsAux x.1.1.1.2 0 slots
      x.2.map fun (sym, sw) => (sym, sw ++ routeSwaps)) := by
    let gx : Primrec (fun x : (((Nat × Nat) × GateCode) × Nat) × List GateCode => x) := Primrec.id
    let g1 := Primrec.fst.comp gx
    let g11 := Primrec.fst.comp g1
    let g12 := Primrec.snd.comp g1
    let g111 := Primrec.fst.comp g11
    let g112 := Primrec.snd.comp g11
    let g1111 := Primrec.fst.comp g111
    let g1112 := Primrec.snd.comp g111
    let g1122 := Primrec.snd.comp g112
    let g2 := Primrec.snd.comp gx
    let hleft : Primrec (fun x : (((Nat × Nat) × GateCode) × Nat) × List GateCode =>
        (List.range x.1.2).map (evalWireCode x.1.1.2.2)) :=
      Primrec.list_map (Primrec.list_range.comp g12)
        (primrec_evalWireCode.comp (g1122.comp Primrec.fst) Primrec.snd).to₂
    let hright : Primrec (fun x : (((Nat × Nat) × GateCode) × Nat) × List GateCode =>
        (List.range auxBound).map (x.1.1.1.1 + ·)) :=
      Primrec.list_map (Primrec.const (List.range auxBound))
        (Primrec.nat_add.comp (g1111.comp Primrec.fst) Primrec.snd).to₂
    let hslots := Primrec.list_append.comp hleft hright
    let hsw := primrec_placeListSwapsAux.comp (g1112.pair ((Primrec.const 0).pair hslots))
    exact Primrec.list_map g2
      ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd) (hsw.comp Primrec.fst))).to₂
  have hexpand : Computable (fun p : (Nat × Nat) × GateCode =>
      match arityOf p.2.1, codeMap p.2.1 with
      | some k, some implCodes =>
        let slots := (List.range k).map (evalWireCode p.2.2) ++
          (List.range auxBound).map (p.1.1 + ·)
        let routeSwaps := placeListSwapsAux p.1.2 0 slots
        implCodes.map fun (p : GateCode) => match p with | (sym, sw) => (sym, sw ++ routeSwaps)
      | _, _ => []) :=
    (Computable.option_casesOn (ha.comp (Computable.fst.comp Computable.snd))
      (Computable.const [])
      (Computable.option_casesOn (hc.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)))
        (Computable.const []) hbody.to_comp.to₂).to₂).of_eq fun p => by
      cases h1 : arityOf p.2.1 <;> cases h2 : codeMap p.2.1 <;> simp [h2]
  have hflat : Computable (fun p : (Nat × Nat) × List GateCode =>
      p.2.flatMap fun gc =>
        match arityOf gc.1, codeMap gc.1 with
        | some k, some implCodes =>
          let slots := (List.range k).map (evalWireCode gc.2) ++
            (List.range auxBound).map (p.1.1 + ·)
          let routeSwaps := placeListSwapsAux p.1.2 0 slots
          implCodes.map fun (p : GateCode) => match p with | (sym, sw) => (sym, sw ++ routeSwaps)
        | _, _ => []) :=
    Primrec.list_flatten.to_comp.comp (computable_list_map Computable.snd
      (hexpand.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂)
  have hw' : Computable (fun r : CircuitCode => r.1 + auxBound) :=
    Primrec.nat_add.to_comp.comp Computable.fst (Computable.const auxBound)
  have hwp : Computable (fun r : CircuitCode => (r.1, r.1 + auxBound)) := Computable.fst.pair hw'
  have hin' : Computable (fun r : CircuitCode => r.2.1 ++ List.replicate auxBound false) :=
    Primrec.list_append.to_comp.comp (Computable.fst.comp Computable.snd)
      (Computable.const (List.replicate auxBound false))
  have hprep' := hflat.comp (hwp.pair (Computable.fst.comp (Computable.snd.comp Computable.snd)))
  have hst' := computable_list_map
    (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
    ((Computable.fst.comp Computable.snd).pair
      ((Computable.fst.comp (Computable.snd.comp Computable.snd)).pair
        ((Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))).pair
          ((Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))).pair
            (hflat.comp ((hwp.comp Computable.fst).pair
              (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))))))))).to₂
  have hout' : Computable (fun r : CircuitCode => r.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  exact (hw'.pair (hin'.pair (hprep'.pair (hst'.pair hout')))).of_eq fun ⟨_, _, _, _, _⟩ => rfl

/-- Helper converting a computable `CircuitCode → CircuitCode` translator into a `Nat.Partrec.Code`
combinator preserving totality. -/
theorem partrec_code_of_circuitMap (tr : CircuitCode → CircuitCode) (htr : Computable tr)
    (code : Nat.Partrec.Code) :
    ∃ code' : Nat.Partrec.Code, ∀ q num raw,
      num ∈ code.eval q → Encodable.decode num = some raw →
      Encodable.encode (tr raw) ∈ code'.eval q := by
  have hf : Computable (fun n : Nat =>
      Option.casesOn (motive := fun _ => Nat) (Encodable.decode n : Option CircuitCode) 0
        (fun raw => Encodable.encode (tr raw))) :=
    Computable.option_casesOn Primrec.decode.to_comp (Computable.const 0)
      (Primrec.encode.to_comp.comp (htr.comp Computable.snd)).to₂
  obtain ⟨cTr, hcTr⟩ := Nat.Partrec.Code.exists_code.mp hf.partrec
  refine ⟨cTr.comp code, fun q num raw hmem hdec => ?_⟩
  change _ ∈ (code.eval q).bind cTr.eval
  refine Part.mem_bind_iff.mpr ⟨num, hmem, ?_⟩
  rw [hcTr]
  have hdn : (Encodable.decode num : Option Nat) = some num := rfl
  simp only [hdn, Part.coe_some, Part.bind_some, Part.mem_map_iff]
  refine ⟨Encodable.encode (tr raw), ?_, rfl⟩
  show Encodable.encode (tr raw) ∈
    Part.some (Option.rec 0 (fun val => Encodable.encode (tr val)) (Encodable.decode num))
  rw [hdec]; exact Part.mem_some _

/-- Uniform gate-library compilation on `Nat.Partrec.Code`: preserves `TotalCircuitCode`,
`PolynomialResources`, `SublogRounds`, and exact `score` on every oracle. -/
theorem uniform_library_compile_code {G₁ G₂ V Ctx : Type} [Encodable G₁] [Encodable G₂] [Encodable V]
    {lib₁ : Library G₁} {lib₂ : Library G₂} (ver : VerifierLibrary V Ctx)
    (C : UniformLibraryCompilation lib₁ lib₂) (code : Nat.Partrec.Code)
    (htot : TotalCircuitCode (V := V) lib₁ code) :
    ∃ code' : Nat.Partrec.Code,
      TotalCircuitCode (V := V) lib₂ code' ∧
      (∀ q O, UniformQuantumCircuit.score lib₂ ver code' q O =
        UniformQuantumCircuit.score lib₁ ver code q O) ∧
      (PolynomialResources lib₁ ver code → PolynomialResources lib₂ ver code') ∧
      (SublogRounds (V := V) lib₁ code → SublogRounds (V := V) lib₂ code') ∧
      ∀ q, (circuitAt (V := V) lib₂ code' q).1 = (circuitAt (V := V) lib₁ code q).1 + C.auxBound ∧
        (circuitAt (V := V) lib₂ code' q).2.paidRounds = (circuitAt (V := V) lib₁ code q).2.paidRounds ∧
        (circuitAt (V := V) lib₂ code' q).2.gateCount ≤ C.lenBound * (circuitAt (V := V) lib₁ code q).2.gateCount := by
  let tr := compileCircuitCode C.arityOf C.codeMap C.auxBound
  obtain ⟨code', htr⟩ := partrec_code_of_circuitMap tr
    (computable_compileCircuitCode C.arityOf C.codeMap C.auxBound C.arity_comp C.codeMap_comp) code
  have hq_info : ∀ q,
      let c := circuitAt (V := V) lib₁ code q
      ∃ (num' : Nat) (raw : CircuitCode) (cp : Program lib₂ V (c.1 + C.auxBound)),
        num' ∈ code'.eval q ∧ Encodable.decode num' = some (tr raw) ∧
        readCircuit lib₂ (tr raw) = some ⟨c.1 + C.auxBound, cp⟩ ∧
        cp.stages.length = c.2.stages.length ∧
        cp.paidRounds = c.2.paidRounds ∧
        cp.gateCount ≤ C.lenBound * c.2.gateCount ∧
        (∀ t, (cp.stage t).budget ver = (c.2.stage t).budget ver ∧
              (cp.stage t).clock ver = (c.2.stage t).clock ver) ∧
        (∀ O, cp.score ver q O = c.2.score ver q O) := by
    intro q
    obtain ⟨num, raw, ⟨w, p⟩, hmem, hdec, hread⟩ := htot q
    have hca : circuitAt (V := V) lib₁ code q = ⟨w, p⟩ :=
      circuitAt_of_generated lib₁ code q num raw ⟨w, p⟩ hmem hdec hread
    rw [hca]
    obtain ⟨cp, hrc, hsl, hpr, hgc, hbc, hsc⟩ := readCircuit_compileCircuitCode C hread
    exact ⟨Encodable.encode (tr raw), raw, cp, htr q num raw hmem hdec, Encodable.encodek _,
      hrc, hsl, hpr, hgc, hbc Ctx ver, hsc Ctx ver q⟩
  have htot' : TotalCircuitCode (V := V) lib₂ code' := fun q => by
    obtain ⟨num', raw, cp, hm, hd, hr, _⟩ := hq_info q
    exact ⟨num', tr raw, ⟨_, cp⟩, hm, hd, hr⟩
  have hscore : ∀ q O, UniformQuantumCircuit.score lib₂ ver code' q O =
      UniformQuantumCircuit.score lib₁ ver code q O := fun q O => by
    obtain ⟨num', raw, cp, hm, hd, hr, _, _, _, _, hsc⟩ := hq_info q
    have hca' : circuitAt (V := V) lib₂ code' q = ⟨_, cp⟩ :=
      circuitAt_of_generated lib₂ code' q num' (tr raw) ⟨_, cp⟩ hm hd hr
    unfold UniformQuantumCircuit.score; rw [hca']
    exact hsc O
  have hpoly : PolynomialResources lib₁ ver code → PolynomialResources lib₂ ver code' := by
    rintro ⟨e, N, hN⟩
    let B := max (C.auxBound + 1) (C.lenBound + 1)
    refine ⟨e + 1, max N B, fun q hq => ?_⟩
    obtain ⟨num', raw, cp, hm, hd, hr, hsl, _, hgc, hbc, _⟩ := hq_info q
    have hca' : circuitAt (V := V) lib₂ code' q = ⟨_, cp⟩ :=
      circuitAt_of_generated lib₂ code' q num' (tr raw) ⟨_, cp⟩ hm hd hr
    have hb := hN q ((le_max_left _ _).trans hq)
    have hqB : B ≤ q + 1 := by have := (le_max_right N B).trans hq; omega
    have hpow1 : (q + 1) ^ e ≤ (q + 1) ^ (e + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ e)
    have hpowC : ∀ K ≤ B, K * (q + 1) ^ e ≤ (q + 1) ^ (e + 1) := fun K hK => by
      rw [pow_succ']; exact Nat.mul_le_mul_right _ (hK.trans hqB)
    have hw_le : (circuitAt (V := V) lib₁ code q).1 + C.auxBound ≤ (q + 1) ^ (e + 1) := by
      have hpos : 1 ≤ (q + 1) ^ e := Nat.one_le_pow _ _ (by omega)
      have h1 : C.auxBound ≤ C.auxBound * (q + 1) ^ e := Nat.le_mul_of_pos_right _ hpos
      have h2 : (C.auxBound + 1) * (q + 1) ^ e ≤ (q + 1) ^ (e + 1) := hpowC _ (le_max_left _ _)
      rw [Nat.add_mul, one_mul] at h2; omega
    dsimp only; rw [hca']
    refine ⟨hw_le, hgc.trans ((Nat.mul_le_mul_left _ hb.2.1).trans
        (hpowC _ ((Nat.le_succ C.lenBound).trans (le_max_right _ _)))),
      by rw [hsl]; exact hb.2.2.1.trans hpow1, fun t ht => ?_⟩
    rw [(hbc t).1, (hbc t).2]
    have hbt := hb.2.2.2 t (Nat.lt_of_lt_of_eq ht hsl)
    exact ⟨hbt.1.trans hpow1, hbt.2.trans hpow1⟩
  have hsub : SublogRounds (V := V) lib₁ code → SublogRounds (V := V) lib₂ code' := by
    intro hs δ hδ; obtain ⟨N, hN⟩ := hs δ hδ
    refine ⟨N, fun q hq => ?_⟩
    obtain ⟨num', raw, cp, hm, hd, hr, _, hpr, _⟩ := hq_info q
    have hca' : circuitAt (V := V) lib₂ code' q = ⟨_, cp⟩ :=
      circuitAt_of_generated lib₂ code' q num' (tr raw) ⟨_, cp⟩ hm hd hr
    dsimp only; rw [hca']; dsimp only; rw [hpr]
    exact hN q hq
  refine ⟨code', htot', hscore, hpoly, hsub, fun q => ?_⟩
  obtain ⟨num', raw, cp, hm, hd, hr, _, hpr, hgc, _⟩ := hq_info q
  have hca' : circuitAt (V := V) lib₂ code' q = ⟨_, cp⟩ :=
    circuitAt_of_generated lib₂ code' q num' (tr raw) ⟨_, cp⟩ hm hd hr
  rw [hca']
  exact ⟨rfl, hpr, hgc⟩

/-- M7 separation transport across compiled gate libraries: any oracle defeating all valid
poly-resource sublog-round generators over `lib₂` defeats all valid generators over `lib₁`. -/
theorem uniform_circuit_separation_transport {G₁ G₂ V Ctx : Type}
    [Encodable G₁] [Encodable G₂] [Encodable V]
    {lib₁ : Library G₁} {lib₂ : Library G₂} (ver : VerifierLibrary V Ctx)
    (C : UniformLibraryCompilation lib₁ lib₂) (O : Oracle)
    (hsep : ∀ gen : Nat.Partrec.Code, TotalCircuitCode (V := V) lib₂ gen →
      PolynomialResources lib₂ ver gen → SublogRounds (V := V) lib₂ gen →
      ∀ floor, ∃ q ≥ floor, UniformQuantumCircuit.score lib₂ ver gen q O < 2 / 3) :
    ∀ gen : Nat.Partrec.Code, TotalCircuitCode (V := V) lib₁ gen →
      PolynomialResources lib₁ ver gen → SublogRounds (V := V) lib₁ gen →
      ∀ floor, ∃ q ≥ floor, UniformQuantumCircuit.score lib₁ ver gen q O < 2 / 3 := by
  intro gen htot hpoly hsub floor
  obtain ⟨gen', htot', hsc', hpoly', hsub', _⟩ := uniform_library_compile_code ver C gen htot
  obtain ⟨q, hq, hbad⟩ := hsep gen' htot' (hpoly' hpoly) (hsub' hsub) floor
  exact ⟨q, hq, by rwa [← hsc' q O]⟩

end UniformGateCompilation

section VerifierLibraryCompilation

/-- Verifier-library compilation preserves state, score, wires, gate count, paid rounds,
stage count, and direct stage count with zero overhead. -/
theorem compileVerifierProgram_spec {G V₁ C₁ V₂ C₂ : Type} {lib : Library G} {wires : Nat}
    {ver₁ : VerifierLibrary V₁ C₁} {ver₂ : VerifierLibrary V₂ C₂}
    (VC : VerifierCompilation ver₁ ver₂) (p : Program lib V₁ wires) :
    let cp := compileVerifierProgram VC p
    cp.stages.length = p.stages.length ∧
    cp.paidRounds = p.paidRounds ∧
    cp.gateCount = p.gateCount ∧
    directStageCount cp = directStageCount p ∧
    (∀ t O, cp.state ver₂ t O = p.state ver₁ t O) ∧
    (∀ q O, cp.score ver₂ q O = p.score ver₁ q O) := by
  let cp := compileVerifierProgram VC p
  have hsl : cp.stages.length = p.stages.length := by simp [cp, compileVerifierProgram]
  have hst_dir : ∀ s : Stage lib V₁ wires,
      (Stage.mk s.layout (match s.kind with | .direct => .direct | .verifier v => .verifier (VC.mapCode v)) s.gates).direct =
        s.direct := fun s => by cases h : s.kind <;> simp [Stage.direct, h]
  have hpr : cp.paidRounds = p.paidRounds := by
    unfold Program.paidRounds; rw [hsl]; congr 1; ext t
    rw [Finset.mem_filter, Finset.mem_filter]
    by_cases ht : t < p.stages.length
    · simp only [Program.stage, cp, compileVerifierProgram, List.getElem?_map,
        List.getElem?_eq_getElem ht, Option.map_some, Option.getD_some]
      cases h : (p.stages[t]'ht).kind <;> simp [Stage.direct, h]
    · simp only [Program.stage, cp, compileVerifierProgram, List.getElem?_map,
        List.getElem?_eq_none (Nat.le_of_not_lt ht), Option.map_none, Option.getD_none, Stage.empty]
      rfl
  have hgc : cp.gateCount = p.gateCount := by
    simp [Program.gateCount, cp, compileVerifierProgram, List.map_map, Function.comp_def]
  have hdc : directStageCount cp = directStageCount p := by
    have hgen : ∀ (ss : List (Stage lib V₁ wires)),
        ((ss.map fun s => Stage.mk s.layout
            (match s.kind with | .direct => .direct | .verifier v => .verifier (VC.mapCode v)) s.gates).filter
          Stage.direct).length = (ss.filter Stage.direct).length := by
      intro ss; induction ss with
      | nil => rfl
      | cons s rest ih =>
        simp only [List.map_cons, List.filter_cons, hst_dir s]
        cases h : s.direct <;> simp [ih]
    exact hgen p.stages
  have hstate : ∀ t O, cp.state ver₂ t O = p.state ver₁ t O := by
    intro t O; induction t with
    | zero => rfl
    | succ t ih =>
      change eval (cp.stage t).gates ((cp.stage t).applyOracle ver₂ O (cp.state ver₂ t O)) =
        eval (p.stage t).gates ((p.stage t).applyOracle ver₁ O (p.state ver₁ t O))
      rw [ih]
      by_cases ht : t < p.stages.length
      · simp only [Program.stage, cp, compileVerifierProgram, List.getElem?_map,
          List.getElem?_eq_getElem ht, Option.map_some, Option.getD_some]
        let s₁ := p.stages[t]'ht
        let s₂ : Stage lib V₂ wires := ⟨s₁.layout,
          match s₁.kind with | .direct => .direct | .verifier v => .verifier (VC.mapCode v), s₁.gates⟩
        have hq_eq : (fun a => (s₂.question ver₂ a).answer O) = (fun a => (s₁.question ver₁ a).answer O) := by
          funext a; simp only [s₂, Stage.question]
          cases h : s₁.kind with
          | direct => simp
          | verifier v => simp; exact (VC.equiv v _ (decodeAddress a) O (decodeAddress_length a)).symm
        change eval s₁.gates (s₂.applyOracle ver₂ O (p.state ver₁ t O)) =
          eval s₁.gates (s₁.applyOracle ver₁ O (p.state ver₁ t O))
        exact congrArg (fun fn => eval s₁.gates (basisRelabel s₁.layout.basis.symm
          (basisPermutation (batchPermutation fn)
            (basisRelabel s₁.layout.basis (p.state ver₁ t O))))) hq_eq
      · simp only [Program.stage, cp, compileVerifierProgram, List.getElem?_map,
          List.getElem?_eq_none (Nat.le_of_not_lt ht), Option.map_none, Option.getD_none]
        rfl
  exact ⟨hsl, hpr, hgc, hdc, hstate, fun q O => by
    unfold Program.score; rw [hsl, hstate]; rfl⟩

theorem readCircuit_mapVerifierCircuitCode {G V₁ C₁ V₂ C₂ : Type}
    [Encodable G] [Encodable V₁] [Encodable V₂]
    {lib : Library G} {ver₁ : VerifierLibrary V₁ C₁} {ver₂ : VerifierLibrary V₂ C₂}
    (VC : UniformVerifierCompilation ver₁ ver₂) {raw : CircuitCode} {wires : Nat}
    {p : Program lib V₁ wires} (hp : readCircuit lib raw = some ⟨wires, p⟩) :
    readCircuit lib (mapVerifierCircuitCode VC.tagMap raw) =
      some ⟨wires, compileVerifierProgram VC.toVerifierCompilation p⟩ := by
  rcases raw with ⟨rw', input, prepare, stages, output⟩
  simp only [readCircuit] at hp
  split at hp
  · rename_i hlen
    dsimp only [mapVerifierCircuitCode]
    simp only [readCircuit, hlen, dite_true]
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
    rcases hp with ⟨bef, hbef, blk, hblk, out, hout, hpair⟩
    have hrw : rw' = wires := congrArg Sigma.fst hpair; subst hrw
    have hp_eq : ⟨fun i => input[i.val]'(by rw [hlen]; exact i.isLt), bef, blk, out⟩ = p :=
      eq_of_heq (Sigma.mk.inj hpair).2
    subst hp_eq
    have hst : ∀ (bcs : List BatchCode) (sts : List (Stage lib V₁ rw')),
        bcs.mapM (readBatch lib rw') = some sts →
        (bcs.map fun (wd, ab, pl, kind, gs) => (wd, ab, pl, kind.map VC.tagMap, gs)).mapM
          (readBatch lib rw') = some (sts.map fun s =>
            ⟨s.layout, match s.kind with | .direct => .direct | .verifier v => .verifier (VC.mapCode v), s.gates⟩) := by
      intro bcs; induction bcs with
      | nil => intro sts h; simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; rfl
      | cons bc rest ih =>
        intro sts h; rcases bc with ⟨wd, ab, pl, kind, gs⟩
        simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
        rcases h with ⟨s, hs, sts', hsts', rfl⟩
        simp only [readBatch] at hs; split at hs
        · rename_i hfit
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
          rcases hs with ⟨ord, hord, kd, hkd, cs, hcs, rfl⟩
          have hkd' : readKind (kind.map VC.tagMap) =
              some (match kd with | .direct => .direct | .verifier v => .verifier (VC.mapCode v)) := by
            cases kind with
            | none => simp [readKind] at hkd; subst hkd; rfl
            | some k =>
              simp only [readKind, Option.map_eq_some_iff] at hkd
              rcases hkd with ⟨v, hv, rfl⟩
              simp [readKind, VC.tagMap_spec k v hv]
          simp only [List.map_cons, List.mapM_cons, readBatch, hfit, dite_true, hord, hkd', hcs, ih sts' hsts',
            bind, Option.bind_some, pure]
        · cases hs
    simp only [hbef, hst stages blk hblk, hout, compileVerifierProgram, bind, Option.bind_some, pure]
    rfl
  · cases hp

theorem computable_mapVerifierCircuitCode (f : Nat → Nat) (hf : Computable f) :
    Computable (mapVerifierCircuitCode f) := by
  have hopt : Computable (fun o : Option Nat => o.map f) :=
    (Computable.option_casesOn Computable.id (Computable.const none)
      (Primrec.option_some.to_comp.comp (hf.comp Computable.snd)).to₂).of_eq fun o => by cases o <;> rfl
  let gr : Computable (fun r : CircuitCode => r) := Computable.id
  have hst := computable_list_map
    (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp gr))))
    ((Computable.fst.comp Computable.snd).pair
      ((Computable.fst.comp (Computable.snd.comp Computable.snd)).pair
        ((Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))).pair
          ((hopt.comp (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))).pair
            (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))))))).to₂
  exact (Computable.fst.pair
    ((Computable.fst.comp Computable.snd).pair
      ((Computable.fst.comp (Computable.snd.comp Computable.snd)).pair
        (hst.pair (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))))).of_eq
    fun ⟨_, _, _, _, _⟩ => rfl

/-- Uniform verifier-library compilation on `Nat.Partrec.Code`: preserves totality, score,
sublog rounds, and (when stage address bits are bounded by a polynomial, e.g. via `wires` whenever
every stage has `0 < width`) polynomial resources. -/
theorem uniform_verifier_compile_code {G V₁ C₁ V₂ C₂ : Type}
    [Encodable G] [Encodable V₁] [Encodable V₂]
    (lib : Library G) {ver₁ : VerifierLibrary V₁ C₁} {ver₂ : VerifierLibrary V₂ C₂}
    (VC : UniformVerifierCompilation ver₁ ver₂) (code : Nat.Partrec.Code)
    (htot : TotalCircuitCode (V := V₁) lib code) :
    ∃ code' : Nat.Partrec.Code,
      TotalCircuitCode (V := V₂) lib code' ∧
      (∀ q O, UniformQuantumCircuit.score lib ver₂ code' q O =
        UniformQuantumCircuit.score lib ver₁ code q O) ∧
      (SublogRounds (V := V₁) lib code → SublogRounds (V := V₂) lib code') ∧
      (PolynomialResources lib ver₁ code →
        (∃ ea Na, ∀ q ≥ Na, ∀ s ∈ (circuitAt (V := V₁) lib code q).2.stages,
          s.layout.addressBits ≤ (q + 1) ^ ea) →
        PolynomialResources lib ver₂ code') := by
  let tr := mapVerifierCircuitCode VC.tagMap
  obtain ⟨code', htr⟩ := partrec_code_of_circuitMap tr
    (computable_mapVerifierCircuitCode VC.tagMap VC.tagMap_comp) code
  have hca_eq : ∀ q,
      let c := circuitAt (V := V₁) lib code q
      ∃ (num' : Nat) (raw : CircuitCode),
        num' ∈ code'.eval q ∧ Encodable.decode num' = some (tr raw) ∧
        readCircuit lib (tr raw) = some ⟨c.1, compileVerifierProgram VC.toVerifierCompilation c.2⟩ := by
    intro q
    obtain ⟨num, raw, ⟨w, p⟩, hm, hd, hr⟩ := htot q
    have hca := circuitAt_of_generated lib code q num raw ⟨w, p⟩ hm hd hr
    rw [hca]
    exact ⟨Encodable.encode (tr raw), raw, htr q num raw hm hd, Encodable.encodek _,
      readCircuit_mapVerifierCircuitCode VC hr⟩
  have htot' : TotalCircuitCode (V := V₂) lib code' := fun q => by
    obtain ⟨num', raw, hm, hd, hr⟩ := hca_eq q
    exact ⟨num', tr raw, _, hm, hd, hr⟩
  have hcat : ∀ q, circuitAt (V := V₂) lib code' q =
      ⟨(circuitAt (V := V₁) lib code q).1,
        compileVerifierProgram VC.toVerifierCompilation (circuitAt (V := V₁) lib code q).2⟩ := fun q => by
    obtain ⟨num', raw, hm, hd, hr⟩ := hca_eq q
    exact circuitAt_of_generated lib code' q num' (tr raw) _ hm hd hr
  refine ⟨code', htot', fun q O => ?_, fun hs δ hδ => ?_, fun ⟨e, N, hN⟩ ⟨ea, Na, hNa⟩ => ?_⟩
  · unfold UniformQuantumCircuit.score; rw [hcat q]
    exact (compileVerifierProgram_spec VC.toVerifierCompilation _).2.2.2.2.2 q O
  · obtain ⟨N, hN⟩ := hs δ hδ
    refine ⟨N, fun q hq => ?_⟩
    dsimp only; rw [hcat q]; dsimp only
    rw [(compileVerifierProgram_spec VC.toVerifierCompilation _).2.1]
    exact hN q hq
  · let E := max e ea
    let D := 1 + (E + 1) * VC.overheadDeg
    refine ⟨max E D, max (max N Na) (max VC.overheadConst 2), fun q hq => ?_⟩
    have hqN : N ≤ q := (le_max_left _ _).trans ((le_max_left _ _).trans hq)
    have hqNa : Na ≤ q := (le_max_right _ _).trans ((le_max_left _ _).trans hq)
    have hqC : VC.overheadConst ≤ q + 1 := by
      have := (le_max_left VC.overheadConst 2).trans ((le_max_right _ _).trans hq); omega
    have hq2 : 3 ≤ q + 1 := by
      have := (le_max_right VC.overheadConst 2).trans ((le_max_right _ _).trans hq); omega
    have hb := hN q hqN
    have hsp := compileVerifierProgram_spec VC.toVerifierCompilation (circuitAt (V := V₁) lib code q).2
    have hpowE : ∀ k ≤ max E D, (q + 1) ^ k ≤ (q + 1) ^ max E D :=
      fun _ hk => Nat.pow_le_pow_right (by omega) hk
    have htrans : ∀ x n : Nat, x ≤ (q + 1) ^ e → n ≤ (q + 1) ^ ea →
        VC.overheadConst * (x + n + 1) ^ VC.overheadDeg ≤ (q + 1) ^ max E D := by
      intro x n hx hn
      have hxE : x ≤ (q + 1) ^ E := hx.trans (Nat.pow_le_pow_right (by omega) (le_max_left e ea))
      have hnE : n ≤ (q + 1) ^ E := hn.trans (Nat.pow_le_pow_right (by omega) (le_max_right e ea))
      have h1E : 1 ≤ (q + 1) ^ E := Nat.one_le_pow _ _ (by omega)
      have hsum : x + n + 1 ≤ (q + 1) ^ (E + 1) := by
        calc x + n + 1 ≤ (q + 1) ^ E + (q + 1) ^ E + (q + 1) ^ E := by omega
          _ = 3 * (q + 1) ^ E := by ring
          _ ≤ (q + 1) * (q + 1) ^ E := Nat.mul_le_mul_right _ hq2
          _ = (q + 1) ^ (E + 1) := (pow_succ' _ _).symm
      have hpow : (x + n + 1) ^ VC.overheadDeg ≤ (q + 1) ^ ((E + 1) * VC.overheadDeg) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left hsum _
      calc VC.overheadConst * (x + n + 1) ^ VC.overheadDeg
          ≤ (q + 1) * (q + 1) ^ ((E + 1) * VC.overheadDeg) := Nat.mul_le_mul hqC hpow
        _ = (q + 1) ^ D := by rw [show D = (E + 1) * VC.overheadDeg + 1 by dsimp [D]; omega, pow_succ']
        _ ≤ (q + 1) ^ max E D := hpowE D (le_max_right _ _)
    dsimp only; rw [hcat q]; dsimp only
    refine ⟨hb.1.trans (hpowE e ((le_max_left e ea).trans (le_max_left _ _))),
      by rw [hsp.2.2.1]; exact hb.2.1.trans (hpowE e ((le_max_left e ea).trans (le_max_left _ _))),
      by rw [hsp.1]; exact hb.2.2.1.trans (hpowE e ((le_max_left e ea).trans (le_max_left _ _))),
      fun t ht => ?_⟩
    have ht1 : t < (circuitAt (V := V₁) lib code q).2.stages.length := Nat.lt_of_lt_of_eq ht hsp.1
    let s := (circuitAt (V := V₁) lib code q).2.stages[t]'ht1
    have hs_eq : (circuitAt (V := V₁) lib code q).2.stage t = s := by
      simp [Program.stage, List.getElem?_eq_getElem ht1, s]
    have hcs_eq : (compileVerifierProgram VC.toVerifierCompilation
        (circuitAt (V := V₁) lib code q).2).stage t =
        ⟨s.layout, match s.kind with | .direct => .direct | .verifier v => .verifier (VC.mapCode v), s.gates⟩ := by
      simp only [Program.stage, compileVerifierProgram, List.getElem?_map,
        List.getElem?_eq_getElem ht1, Option.map_some, Option.getD_some, s]
      rfl
    have hbt := hb.2.2.2 t ht1; rw [hs_eq] at hbt
    have ha_le : s.layout.addressBits ≤ (q + 1) ^ ea := hNa q hqNa s (List.getElem_mem _)
    rw [hcs_eq]
    cases hk : s.kind with
    | direct =>
      simp only [Stage.budget, Stage.clock, hk] at hbt ⊢
      exact ⟨hbt.1.trans (hpowE e ((le_max_left e ea).trans (le_max_left _ _))),
        hbt.2.trans (hpowE e ((le_max_left e ea).trans (le_max_left _ _)))⟩
    | verifier v =>
      simp only [hk, Stage.budget, Stage.clock] at hbt ⊢
      exact ⟨(VC.time_le v _).trans (htrans _ _ hbt.1 ha_le),
        (VC.space_le v _).trans (htrans _ _ hbt.2 ha_le)⟩

private theorem unpack_pack_verifier (V : Relative.Verifier) :
    unpackRelativeVerifier (packRelativeVerifier V) = V := by
  rcases V with ⟨code, ⟨⟨coeff⟩⟩⟩; rfl

/-- Embed any single `Relative.Verifier` into `universalRelativeVerifierLibrary` uniformly with
constant overhead (`1`, degree `1`). -/
def unitToUniversalVerifier (V : Relative.Verifier) :
    UniformVerifierCompilation (Relative.Coherent.library V) universalRelativeVerifierLibrary where
  mapCode _ := packRelativeVerifier V
  equiv _ n w O _ := by
    have htr : ∀ (sp time : Nat) (f : Relative.Coherent.Frame),
        ClockedVerifier.traces (universalRelativeVerifierLibrary.step (packRelativeVerifier V)) sp time
          (packRelativeVerifier V, f) =
        ClockedVerifier.traces (Relative.Coherent.resume V) sp time f := by
      intro sp time; induction time with
      | zero =>
        intro f; simp only [ClockedVerifier.traces, universalRelativeVerifierLibrary, unpack_pack_verifier]
        cases Relative.Coherent.resume V f with
        | halt b => cases b <;> rfl
        | continueAt _ => rfl
        | choose _ _ => rfl
        | ask _ _ _ => rfl
      | succ time ih =>
        intro f; simp only [ClockedVerifier.traces, universalRelativeVerifierLibrary, unpack_pack_verifier]
        cases Relative.Coherent.resume V f with
        | halt _ => rfl
        | continueAt d => exact ih d
        | choose y n' => exact congrArg₂ (· ++ ·) (ih y) (ih n')
        | ask w y n' =>
          dsimp only; split
          · exact congrArg₂ (· ++ ·) (congrArg (List.map ((w, true) :: ·)) (ih y))
              (congrArg (List.map ((w, false) :: ·)) (ih n'))
          · rfl
    have hq : ClockedVerifier.query (Relative.Coherent.library V |>.step ())
        ((Relative.Coherent.library V).time () n) ((Relative.Coherent.library V).space () n)
        ((Relative.Coherent.library V).initial () w) =
      ClockedVerifier.query (universalRelativeVerifierLibrary.step (packRelativeVerifier V))
        (universalRelativeVerifierLibrary.time (packRelativeVerifier V) n)
        (universalRelativeVerifierLibrary.space (packRelativeVerifier V) n)
        (universalRelativeVerifierLibrary.initial (packRelativeVerifier V) w) := by
      have ht_eq : universalRelativeVerifierLibrary.time (packRelativeVerifier V) n = V.clock.eval n := by
        simp [universalRelativeVerifierLibrary, unpack_pack_verifier]
      have hs_eq : universalRelativeVerifierLibrary.space (packRelativeVerifier V) n = V.clock.eval n := by
        simp [universalRelativeVerifierLibrary, unpack_pack_verifier]
      have hi_eq : universalRelativeVerifierLibrary.initial (packRelativeVerifier V) w =
          (packRelativeVerifier V, (Relative.Coherent.library V).initial () w) := by
        simp [universalRelativeVerifierLibrary, unpack_pack_verifier]
      rw [ht_eq, hs_eq, hi_eq]
      dsimp only [ClockedVerifier.query, Relative.Coherent.library]
      congr 1; funext tests; rw [htr]
    exact congrArg (fun q => q.answer O) hq
  tagMap _ := Encodable.encode (packRelativeVerifier V)
  tagMap_spec _ _ _ := Encodable.encodek _
  tagMap_comp := Computable.const _
  overheadDeg := 1
  overheadConst := 1
  time_le _ n := by simp [universalRelativeVerifierLibrary, Relative.Coherent.library, unpack_pack_verifier]; omega
  space_le _ n := by simp [universalRelativeVerifierLibrary, Relative.Coherent.library, unpack_pack_verifier]; omega

end VerifierLibraryCompilation

section CrossModelTranslations

/-- Translate `QuantumOracleCircuit.Program` to `GateQueryProgram lib LayerQuery wires` preserving
exact wires, gate count, rounds, schedule, state, and score. -/
theorem programToGateQuery_spec {G V C : Type} {lib : Library G} {wires : Nat}
    (ver : VerifierLibrary V C) (p : Program lib V wires) :
    let gp := programToGateQuery ver p
    gp.totalWires = wires ∧
    gp.gateCount = p.gateCount ∧
    gp.rounds = p.stages.length ∧
    gp.schedule = p.stages.map (fun s => s.layout.width) ∧
    (∀ O : Oracle, gp.state (fun q => q.answer O) = p.state ver p.stages.length O) ∧
    (∀ (q : Nat) (O : Oracle), gp.successProb (fun lq => lq.answer O) (orderedLayerLabel q O) =
      p.score ver q O) := by
  let gp := programToGateQuery ver p
  have hstate : ∀ O : Oracle, gp.state (fun q => q.answer O) = p.state ver p.stages.length O := by
    intro O
    rw [program_state_eq_foldl ver p O p.stages.length le_rfl, List.take_of_length_le le_rfl]
    unfold GateQueryProgram.state GateQueryProgram.start Program.start runStages
    dsimp only [gp, programToGateQuery]
    rw [List.foldl_map]; rfl
  exact ⟨rfl, by simp [GateQueryProgram.gateCount, Program.gateCount, programToGateQuery, List.map_map, Function.comp_def],
    by simp [GateQueryProgram.rounds, programToGateQuery],
    by simp [GateQueryProgram.schedule, programToGateQuery, List.map_map, Function.comp_def],
    hstate, fun q O => by unfold GateQueryProgram.successProb Program.score; rw [hstate O]; rfl⟩

private theorem stageQueryBudget_le {G : Type} {lib : Library G} {wires : Nat}
    (s : GateStage lib LayerQuery wires) (bits : Bits s.layout.addressBits) :
    (s.decode bits).budget ≤ stageQueryBudget s := by
  have hbv : binaryValue bits < 2 ^ s.layout.addressBits := binary_bound bits
  have hmem : (s.decode bits).budget ∈
      (List.finRange (2 ^ s.layout.addressBits)).map fun idx =>
        (s.decode (binaryTranscript s.layout.addressBits idx.val)).budget := by
    refine List.mem_map.mpr ⟨⟨binaryValue bits, hbv⟩, List.mem_finRange _, ?_⟩
    rw [encode_binaryValue]
  exact foldr_max_le _ _ hmem

private theorem stageQueryClock_le {G : Type} {lib : Library G} {wires : Nat}
    (s : GateStage lib LayerQuery wires) (bits : Bits s.layout.addressBits) :
    (s.decode bits).clock ≤ stageQueryClock s := by
  have hbv : binaryValue bits < 2 ^ s.layout.addressBits := binary_bound bits
  have hmem : (s.decode bits).clock ∈
      (List.finRange (2 ^ s.layout.addressBits)).map fun idx =>
        (s.decode (binaryTranscript s.layout.addressBits idx.val)).clock := by
    refine List.mem_map.mpr ⟨⟨binaryValue bits, hbv⟩, List.mem_finRange _, ?_⟩
    rw [encode_binaryValue]
  exact foldr_max_le _ _ hmem

/-- Embed any `GateQueryProgram lib LayerQuery wires` into `LayerTrial (Bits wires)` with a
declared direct-stage indicator `direct`. -/
noncomputable def gateQueryToLayerTrial {G : Type} {lib : Library G} {wires : Nat}
    (p : GateQueryProgram lib LayerQuery wires) (direct : Nat → Bool)
    (hmem : ∀ t, direct t = true → ∀ s, p.stages[t]? = some s → ∀ bits, ∃ w, s.decode bits = .member w) :
    LayerTrial (Bits wires) :=
  let emptyStage : GateStage lib LayerQuery wires :=
    ⟨⟨0, 0, Nat.zero_le _, Equiv.refl _⟩, fun _ => .member [], []⟩
  let st (t : Nat) := p.stages[t]?.getD emptyStage
  { initial := p.start
    initial_unit := by
      have h := (eval_isometry p.prepare).dist_eq (EuclideanSpace.single p.input 1) 0
      rw [eval_zero, dist_zero_right, dist_zero_right] at h
      simpa [GateQueryProgram.start, EuclideanSpace.single, PiLp.norm_single] using h
    batch t :=
      { Label := Bits (st t).layout.addressBits
        Work := Bits (wires - ((st t).layout.width * (st t).layout.addressBits + (st t).layout.width))
        width := (st t).layout.width
        layout := (st t).layout.basis
        question := (st t).decode
        budget := stageQueryBudget (st t)
        bounded := stageQueryBudget_le (st t) }
    post t := eval (st t).gates
    post_isometry t := eval_isometry (st t).gates
    post_zero t := eval_zero (st t).gates
    output := p.read
    stages := p.stages.length
    clock := (Finset.range p.stages.length).sup fun t => stageQueryClock (st t)
    local_queries t ht bits := (stageQueryClock_le (st t) bits).trans
      (Finset.le_sup (f := fun i => stageQueryClock (st i)) (Finset.mem_range.mpr ht))
    direct := direct
    members t hd bits := by
      dsimp only [st] at bits ⊢
      generalize hopt : p.stages[t]? = opt at bits ⊢
      cases opt with
      | none => exact ⟨[], rfl⟩
      | some s => exact hmem t hd s hopt bits }

theorem gateQueryToLayerTrial_spec {G : Type} {lib : Library G} {wires : Nat}
    (p : GateQueryProgram lib LayerQuery wires) (direct : Nat → Bool)
    (hmem : ∀ t, direct t = true → ∀ s, p.stages[t]? = some s → ∀ bits, ∃ w, s.decode bits = .member w) :
    let tr := gateQueryToLayerTrial p direct hmem
    tr.stages = p.rounds ∧
    (∀ O : Oracle, tr.state tr.stages O = p.state (fun lq => lq.answer O)) ∧
    (∀ (q : Nat) (O : Oracle), tr.score q O =
      p.successProb (fun lq => lq.answer O) (orderedLayerLabel q O)) := by
  let tr := gateQueryToLayerTrial p direct hmem
  have hpref : ∀ (O : Oracle) (k : Nat), k ≤ p.stages.length →
      tr.state k O = runStages (p.stages.take k) (fun lq => lq.answer O) p.start := by
    intro O k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hlt : k < p.stages.length := hk
      rw [List.take_succ_eq_append_getElem hlt]
      simp only [LayerTrial.state, runPrefix, LayerTrial.step, tr, gateQueryToLayerTrial,
        runStages, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let emptyStage : GateStage lib LayerQuery wires :=
        ⟨⟨0, 0, Nat.zero_le _, Equiv.refl _⟩, fun _ => .member [], []⟩
      have hrep := List.getElem?_eq_getElem hlt
      have hfn : ∀ (s : GateStage lib LayerQuery wires),
          eval s.gates (basisRelabel s.layout.basis.symm
            (basisPermutation (batchPermutation fun u => (s.decode u).answer O)
              (basisRelabel s.layout.basis (tr.state k O)))) =
          eval s.gates (s.applyOracle (fun lq => lq.answer O) (runStages (p.stages.take k) (fun lq => lq.answer O) p.start)) := fun s =>
        congrArg (fun st => eval s.gates (s.applyOracle (fun lq => lq.answer O) st)) (ih hlt.le)
      change eval (p.stages[k]?.getD emptyStage).gates
        (basisRelabel (p.stages[k]?.getD emptyStage).layout.basis.symm
          (basisPermutation (batchPermutation fun u => ((p.stages[k]?.getD emptyStage).decode u).answer O)
            (basisRelabel (p.stages[k]?.getD emptyStage).layout.basis (tr.state k O)))) = _
      generalize hopt : p.stages[k]? = opt at hrep ⊢
      rw [hrep]
      exact hfn (p.stages[k]'hlt)
  have hst_all (O : Oracle) : tr.state tr.stages O = p.state (fun lq => lq.answer O) :=
    (hpref O p.stages.length le_rfl).trans (by rw [List.take_of_length_le le_rfl]; rfl)
  exact ⟨rfl, hst_all, fun q O => by unfold LayerTrial.score GateQueryProgram.successProb; rw [hst_all O]; rfl⟩

/-- Exact state correspondence between `QuantumOracleCircuit.Program` on a hidden-witness oracle
and its `WitnessSchedule` image `programWitnessSchedule`. -/
theorem programToWitnessSchedule_spec {G V C : Type} {lib : Library G} {wires : Nat}
    (ver : VerifierLibrary V C) (p : Program lib V wires) (q : Nat) (bg : Oracle)
    (i : Fin ((2 ^ q - 1) + 1)) (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))) (t : Nat) :
    p.state ver t (install q bg (witnessPayload q (OrderedWitness.active i) z)) =
      runPrefix ((programWitnessSchedule ver p q bg).original (OrderedWitness.active i))
        (fun _ => p.start) t z := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Program.state, runPrefix] at ih ⊢
    rw [ih]; congr 1
    simp only [Stage.applyOracle, programWitnessSchedule, WitnessBatch.applyAnswers]
    congr 4; funext a
    exact (LayerQuery.compile_answer q bg ((p.stage t).question ver a)
      (OrderedWitness.active i) z).symm

/-- Exact translation from any `GateQueryProgram` over `Fin (a + 2)` to an
`OrderedAdversary.PhasePlan` (bit-query to phase-query equivalence). -/
theorem gateQueryToPhasePlan_spec {G : Type} {lib : Library G} {a wires : Nat}
    (p : GateQueryProgram lib (Fin (a + 2)) wires) :
    ∃ Q : OrderedAdversary.PhasePlan (Bits wires) a (fun t => p.widthAt t),
      ∀ i : Fin (a + 1), Q.state p.rounds i = p.state (thresholdAnswer i) := by
  obtain ⟨post, hpost⟩ := p.toPlan_linear_post
  obtain ⟨Q, hQ⟩ := ordered_bit_plan_phase_form p.toPlan p.rounds post (fun t _ x => hpost t x)
  exact ⟨Q, fun i => (hQ i).trans (p.toPlan_state (thresholdAnswer i))⟩

end CrossModelTranslations

end NPOracle.OracleDiagonal.QuantumTranslate
