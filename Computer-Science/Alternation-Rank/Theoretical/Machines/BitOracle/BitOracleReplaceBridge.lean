import Theoretical.Machines.BitOracle.BitOracleReplaceModel
import Theoretical.Machines.BitOracle.BitMachineComposeBridge

namespace NPOracle.BitOracleReplace

open Turing StateTransition

variable {M : Source} {Q : Query} {oracle : List Bool → List Bool}

abbrev Runs (M : Source) (Q : Query) (oracle : List Bool → List Bool)
    (a b : Cfg M Q) (n : Nat) := Nonempty (EvalsToInTime ((machine M Q).step oracle) a (some b) n)

theorem one {a b : Cfg M Q} (h : (machine M Q).step oracle a = some b) : Runs M Q oracle a b 1 :=
  ⟨⟨⟨1,h⟩,le_rfl⟩⟩

theorem follow {a b c : Cfg M Q} {p q : Nat} (h : Runs M Q oracle a b p) (k : Runs M Q oracle b c q) :
    Runs M Q oracle a c (p+q) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans ((machine M Q).step oracle) p q _ _ _ h k⟩

theorem widen {a b : Cfg M Q} {p q : Nat} (h : Runs M Q oracle a b p) (le : p ≤ q) :
    Runs M Q oracle a b q := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

theorem ordinary {a : Cfg M Q} {l : Labels M Q} (label : a.l = some l) (quiet : calls Q l = false) :
    (machine M Q).step oracle a = (machine M Q).toFinTM2.step a := by
  unfold BitValueOracleTime.Machine.step
  rw [label]
  change (if calls Q l then _ else _) = _
  simp only [quiet,Bool.false_eq_true,↓reduceIte]

theorem main_inj : Function.Injective (mainPhase M Q).slot := fun _ _ e => Sum.inl.inj e

theorem query_inj (l : M.base.Λ) (r : M.base.σ) : Function.Injective (queryPhase M Q l r).slot :=
  fun _ _ e => Option.some.inj (Sum.inr.inj e)

theorem main_place (t : ∀ k, List (M.base.Γ k)) :
    StackPhaseLink.place (mainPhase M Q) (fun _ => []) t = frozen M Q t := by
  apply StackPhaseLink.place_agrees _ main_inj
  · intro k
    rfl
  · intro k h
    rcases k with (u | v)
    · exact False.elim (h ⟨u,rfl⟩)
    · rfl

variable (M Q)

private theorem tape_src (t : ∀ k, List (M.base.Γ k)) (src new : List (M.base.Γ M.queryStack))
    (scratch : List Bool) (dst : List (Q.Γ Q.k₀)) :
    letI := (machine M Q).kDecidableEq
    Function.update (bridgeTapes M Q t src scratch dst) (.inl M.queryStack) new =
      bridgeTapes M Q t new scratch dst := by
  let _ := M.base.kDecidableEq
  funext k
  rcases k with (a | b)
  · by_cases h : a = M.queryStack
    · subst a
      simp [bridgeTapes]
    · rw [Function.update_of_ne (fun e => h (Sum.inl.inj e))]
      change Function.update t M.queryStack src a = Function.update t M.queryStack new a
      rw [Function.update_of_ne h,Function.update_of_ne h]
  · rw [Function.update_of_ne Sum.inr_ne_inl]
    cases b <;> rfl

private theorem tape_scratch (t : ∀ k, List (M.base.Γ k)) (src : List (M.base.Γ M.queryStack))
    (scratch new : List Bool) (dst : List (Q.Γ Q.k₀)) :
    letI := (machine M Q).kDecidableEq
    Function.update (bridgeTapes M Q t src scratch dst) (.inr none) new =
      bridgeTapes M Q t src new dst := by
  funext k
  rcases k with (a | (_ | b))
  · exact Function.update_of_ne (β := fun k => List (Alphabet M Q k)) (a' := .inr none) Sum.inl_ne_inr new _
  · exact Function.update_self _ _ _
  · exact Function.update_of_ne (β := fun k => List (Alphabet M Q k)) (a' := .inr none)
      (fun e => Option.some_ne_none _ (Sum.inr.inj e)) new _

private theorem tape_dst (t : ∀ k, List (M.base.Γ k)) (src : List (M.base.Γ M.queryStack))
    (scratch : List Bool) (dst new : List (Q.Γ Q.k₀)) :
    letI := (machine M Q).kDecidableEq
    Function.update (bridgeTapes M Q t src scratch dst) (.inr (some Q.k₀)) new =
      bridgeTapes M Q t src scratch new := by
  funext k
  rcases k with (a | (_ | b))
  · exact Function.update_of_ne (β := fun k => List (Alphabet M Q k)) (a' := .inr (some Q.k₀)) Sum.inl_ne_inr new _
  · exact Function.update_of_ne (β := fun k => List (Alphabet M Q k)) (a' := .inr (some Q.k₀))
      (fun e => Option.some_ne_none _ (Sum.inr.inj e).symm) new _
  · by_cases h : b = Q.k₀
    · subst b
      simp [bridgeTapes,BitMachineCompose.init_at]
    · rw [Function.update_of_ne (fun e => h (Option.some.inj (Sum.inr.inj e)))]
      simp [bridgeTapes,BitMachineCompose.init_else _ _ h]

private theorem src_at (t : ∀ k, List (M.base.Γ k)) (src : List (M.base.Γ M.queryStack))
    (scratch : List Bool) (dst : List (Q.Γ Q.k₀)) :
    bridgeTapes M Q t src scratch dst (.inl M.queryStack) = src := by
  let _ := M.base.kDecidableEq
  exact Function.update_self _ _ _

private theorem query_start (l : M.base.Λ) (r : M.base.σ) (t : ∀ k, List (M.base.Γ k))
    (dst : List (Q.Γ Q.k₀)) :
    queryImage M Q l r t (initList Q.toFinTM2 dst) =
      ⟨some (.query l r Q.main), .inr (.inl Q.initialState),bridgeTapes M Q t (t M.queryStack) [] dst⟩ := by
  refine congrArg (TM2.Cfg.mk (some (.query l r Q.main : Labels M Q))
    (.inr (.inl Q.initialState) : Register M Q)) ?_
  apply StackPhaseLink.place_agrees _ (query_inj l r)
  · intro k
    rfl
  · intro k h
    rcases k with (a | (_ | b))
    · let _ := M.base.kDecidableEq
      change Function.update t M.queryStack (t M.queryStack) a = t a
      exact congrFun (Function.update_eq_self M.queryStack t) a
    · rfl
    · exact False.elim (h ⟨b,rfl⟩)

theorem begin_snapshot (l : M.base.Λ) (r : M.base.σ) (t : ∀ k, List (M.base.Γ k))
    (ask : M.calls l = true) :
    (machine M Q).step oracle (mainImage M Q ⟨some l,r,t⟩) =
      some (⟨some (.take l r), .inl r,bridgeTapes M Q t (t M.queryStack) [] []⟩ : Cfg M Q) := by
  rw [ordinary (l := .main l) (a := mainImage M Q ⟨some l,r,t⟩) rfl rfl]
  change some (TM2.stepAux (instructions M Q (.main l)) (.inl r)
    (StackPhaseLink.place (mainPhase M Q) (fun _ => []) t)) = _
  simp only [instructions,ask,↓reduceIte,TM2.stepAux,mainPhase,Sum.elim_inl,id_eq]
  refine congrArg (fun b => some (TM2.Cfg.mk (some (.take l r : Labels M Q)) (.inl r : Register M Q) b)) ?_
  change StackPhaseLink.place (mainPhase M Q) (fun _ => []) t = _
  rw [main_place]
  funext k
  rcases k with (a | (_ | b))
  · let _ := M.base.kDecidableEq
    change t a = Function.update t M.queryStack (t M.queryStack) a
    exact (congrFun (Function.update_eq_self M.queryStack t) a).symm
  · rfl
  · exact (BitMachineCompose.init_empty Q.toFinTM2 b).symm

private theorem take_cell (l : M.base.Λ) (r : M.base.σ) (t : ∀ k, List (M.base.Γ k))
    (reg : Register M Q) (b : M.base.Γ M.queryStack) (src : List (M.base.Γ M.queryStack)) (scratch : List Bool) :
    (machine M Q).step oracle ⟨some (.take l r),reg,bridgeTapes M Q t (b::src) scratch []⟩ =
      some (bridge M Q (.take l r) t src (M.queryAlphabet b::scratch) []) := by
  rw [ordinary (l := .take l r) (a := ⟨some (.take l r),reg,_⟩) rfl rfl]
  change some (TM2.stepAux (instructions M Q (.take l r)) reg (bridgeTapes M Q t (b::src) scratch [])) = _
  simp only [instructions,TM2.stepAux,src_at,List.head?_cons,List.tail_cons,Option.map_some,
    BitMachineCompose.digit,Sum.elim_inr,id_eq,Option.isSome_some,Option.getD_some,Bool.cond_true,jump]
  rw [tape_src,tape_scratch]
  rfl

private theorem take_last (l : M.base.Λ) (r : M.base.σ) (t : ∀ k, List (M.base.Γ k))
    (reg : Register M Q) (scratch : List Bool) :
    (machine M Q).step oracle ⟨some (.take l r),reg,bridgeTapes M Q t [] scratch []⟩ =
      some (bridge M Q (.restore l r) t [] scratch []) := by
  rw [ordinary (l := .take l r) (a := ⟨some (.take l r),reg,_⟩) rfl rfl]
  change some (TM2.stepAux (instructions M Q (.take l r)) reg (bridgeTapes M Q t [] scratch [])) = _
  simp only [instructions,TM2.stepAux,src_at,List.head?_nil,List.tail_nil,Option.map_none,
    BitMachineCompose.digit,Sum.elim_inr,id_eq,Option.isSome_none,Bool.cond_false,jump]
  rw [tape_src]
  rfl

private theorem restore_cell (l : M.base.Λ) (r : M.base.σ) (t : ∀ k, List (M.base.Γ k))
    (src : List (M.base.Γ M.queryStack)) (b : Bool) (scratch : List Bool) (dst : List (Q.Γ Q.k₀)) :
    (machine M Q).step oracle (bridge M Q (.restore l r) t src (b::scratch) dst) =
      some (bridge M Q (.restore l r) t (M.queryAlphabet.symm b::src) scratch (Q.inputAlphabet.symm b::dst)) := by
  rw [ordinary (l := .restore l r) (a := bridge M Q (.restore l r) t src (b::scratch) dst) rfl rfl]
  change some (TM2.stepAux (instructions M Q (.restore l r)) _ (bridgeTapes M Q t src (b::scratch) dst)) = _
  simp only [instructions,TM2.stepAux,show bridgeTapes M Q t src (b::scratch) dst (.inr none) = b::scratch from rfl,
    List.head?_cons,List.tail_cons,BitMachineCompose.digit,Sum.elim_inr,id_eq,Option.isSome_some,Option.getD_some,
    Bool.cond_true,jump,tape_scratch,src_at,tape_src]
  simp only [show bridgeTapes M Q t (M.queryAlphabet.symm b::src) scratch dst (.inr (some Q.k₀)) =
    (initList Q.toFinTM2 dst).stk Q.k₀ from rfl,BitMachineCompose.init_at,tape_dst]
  rfl

private theorem restore_last (l : M.base.Λ) (r : M.base.σ) (t : ∀ k, List (M.base.Γ k))
    (src : List (M.base.Γ M.queryStack)) (dst : List (Q.Γ Q.k₀)) :
    (machine M Q).step oracle (bridge M Q (.restore l r) t src [] dst) =
      some (⟨some (.query l r Q.main),.inr (.inl Q.initialState),bridgeTapes M Q t src [] dst⟩ : Cfg M Q) := by
  rw [ordinary (l := .restore l r) (a := bridge M Q (.restore l r) t src [] dst) rfl rfl]
  change some (TM2.stepAux (instructions M Q (.restore l r)) _ (bridgeTapes M Q t src [] dst)) = _
  simp only [instructions,TM2.stepAux,show bridgeTapes M Q t src [] dst (.inr none) = [] from rfl,
    List.head?_nil,List.tail_nil,BitMachineCompose.digit,Sum.elim_inr,id_eq,Option.isSome_none,
    Bool.cond_false,tape_scratch]

abbrev Segment {X : Type} (δ : X → Option X) (a b : X) (n : Nat) :=
  Nonempty (EvalsToInTime δ a (some b) n)

namespace Segment

variable {X : Type} {δ : X → Option X} {a b c : X} {m n : Nat}

theorem single (h : δ a = some b) : Segment δ a b 1 := ⟨⟨⟨1,h⟩,le_rfl⟩⟩

theorem join (h : Segment δ a b m) (g : Segment δ b c n) : Segment δ a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans δ m n _ _ _ h g⟩

theorem extend (h : Segment δ a b m) (le : m ≤ n) : Segment δ a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

end Segment

section Copy

variable {δ : Cfg M Q → Option (Cfg M Q)}
  (quiet : ∀ (l : Labels M Q) (r : Register M Q) (t : ∀ k, List (Alphabet M Q k)),
    calls Q l = false → δ ⟨some l,r,t⟩ = (machine M Q).step oracle ⟨some l,r,t⟩)
include quiet

private theorem take_run (l : M.base.Λ) (r : M.base.σ) (t : ∀ k, List (M.base.Γ k))
    (reg : Register M Q) (src : List (M.base.Γ M.queryStack)) (rev : List Bool) :
    Segment δ ⟨some (.take l r),reg,bridgeTapes M Q t src rev []⟩
      (bridge M Q (.restore l r) t [] ((src.map M.queryAlphabet).reverse++rev) []) (src.length+1) := by
  induction src generalizing rev reg with
  | nil => exact Segment.single ((quiet (.take l r) reg _ rfl).trans (take_last M Q l r t reg rev))
  | cons b src ih =>
    have step := Segment.single ((quiet (.take l r) _ _ rfl).trans (take_cell M Q l r t reg b src rev))
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm 1 (src.length+1)] using Segment.join step (ih _ _)

private theorem restore_run (l : M.base.Λ) (r : M.base.σ) (t : ∀ k, List (M.base.Γ k))
    (src : List (M.base.Γ M.queryStack)) (rev : List Bool) (dst : List (Q.Γ Q.k₀)) :
    Segment δ (bridge M Q (.restore l r) t src rev dst)
      ⟨some (.query l r Q.main),.inr (.inl Q.initialState),
        bridgeTapes M Q t (rev.reverse.map M.queryAlphabet.symm++src) [] (rev.reverse.map Q.inputAlphabet.symm++dst)⟩
      (rev.length+1) := by
  induction rev generalizing src dst with
  | nil => exact Segment.single ((quiet (.restore l r) _ _ rfl).trans (restore_last M Q l r t src dst))
  | cons b rev ih =>
    have step := Segment.single ((quiet (.restore l r) _ _ rfl).trans (restore_cell M Q l r t src b rev dst))
    simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.singleton_append,List.length_cons,Nat.add_comm 1 (rev.length+1)] using! Segment.join step (ih _ _)

/-- All cells of the old query tape are reproduced in their initial
order while a second copy is converted into the subroutine's alphabet. -/
theorem snapshot_via (l : M.base.Λ) (r : M.base.σ) (t : ∀ k, List (M.base.Γ k)) (ask : M.calls l = true) :
    Segment δ (mainImage M Q ⟨some l,r,t⟩)
      (queryImage M Q l r t (initList Q.toFinTM2 (((t M.queryStack).map M.queryAlphabet).map Q.inputAlphabet.symm)))
      (1+2*((t M.queryStack).length+1)) := by
  let raw := (t M.queryStack).map M.queryAlphabet
  have srcBack : raw.map M.queryAlphabet.symm = t M.queryStack := by simp [raw,List.map_map,Function.comp_def]
  have s := take_run M Q quiet l r t (.inl r) (t M.queryStack) []
  simp only [List.append_nil] at s
  have f := restore_run M Q quiet l r t [] raw.reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,srcBack,raw,List.length_map] at f
  have f' : Segment δ (bridge M Q (.restore l r) t [] raw.reverse [])
      (queryImage M Q l r t (initList Q.toFinTM2 (raw.map Q.inputAlphabet.symm)))
      ((t M.queryStack).length+1) := by
    rw [query_start]
    simpa only [raw] using f
  have beginStep := (quiet (.main l) (.inl r) (StackPhaseLink.place (mainPhase M Q) (fun _ => []) t) rfl).trans
    (begin_snapshot M Q l r t ask)
  have seq := Segment.join (Segment.single beginStep) (Segment.join s f')
  simpa only [two_mul] using! seq

end Copy

theorem snapshot (l : M.base.Λ) (r : M.base.σ) (t : ∀ k, List (M.base.Γ k)) (ask : M.calls l = true) :
    Runs M Q oracle (mainImage M Q ⟨some l,r,t⟩)
      (queryImage M Q l r t (initList Q.toFinTM2 (((t M.queryStack).map M.queryAlphabet).map Q.inputAlphabet.symm)))
      (1+2*((t M.queryStack).length+1)) := by
  exact snapshot_via M Q (oracle := oracle) (fun _ _ _ _ => rfl) l r t ask

end NPOracle.BitOracleReplace
