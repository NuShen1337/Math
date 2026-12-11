import Theoretical.CCA2.Implementation.NativeCCAPublicOracleWiring

set_option backward.isDefEq.respectTransparency false

/-! Actual G/J/H/T transitions: generate the trusted full row, reuse its
cached value, expose one requested projection, and retain the public state.
Unused row fields and discarded fresh packets are absent from reply wires.
-/
namespace NuSeal.NativeCCA.PublicOracleCircuit
open NandArithmetic FiniteRealLaw ClassicalOracleBackend PublicOracleWiring
abbrev Bits := WordEncryption.Bits

def generate {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) (op : Domain) :
    Circuit (rawWidth base ell t q op) (rawWidth base ell t q op+valueWidth base ell t) :=
  (Circuit.select id).fanout
    ((CachedRowFactory.primitive base ell t).circuit.relabel (factoryLabels base ell t q op))

def process {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) (op : Domain) :
    Circuit (rawWidth base ell t q op) (CacheAccess.outputWidth ell (valueWidth base ell t) q) :=
  ((generate base ell t q op).comp (Circuit.select (cacheLabels base ell t q op))).comp
    (CacheAccess.circuit ell (valueWidth base ell t) q)

def carrier {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) (op : Domain) :
    Circuit (rawWidth base ell t q op) (carrierWidth base ell t q op) :=
  (Circuit.select id).fanout (process base ell t q op)

def projection {p c ell t : Nat} (base : Primitive (p+1) c) (op : Domain) (masked : Bool)
    (value : Bits (valueWidth base ell t)) : Bits (replyWidth (ell*base.coins) t op) :=
  match op with
  | .coins => (CachedRowFactory.decodeBundle base value).1
  | .confirm => (CachedRowFactory.decodeBundle base value).2.1
  | .pad => fun _ => (CachedRowFactory.decodeBundle base value).2.2.1
  | .auth => (CachedRowFactory.decodeBundle base value).2.2.2 masked

def replyCircuit {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) :
    (op : Domain) → Circuit (carrierWidth base ell t q op) (replyWidth (ell*base.coins) t op)
  | .coins => Circuit.select (fun i => valueIndex base ell t q .coins
      ((OracleBundle.coinsIndex (ell*base.coins) t i).castAdd (ell*c)))
  | .confirm => Circuit.select (fun i => valueIndex base ell t q .confirm
      ((OracleBundle.confirmIndex (ell*base.coins) t i).castAdd (ell*c)))
  | .pad => Circuit.select (fun _ => valueIndex base ell t q .pad
      ((OracleBundle.padIndex (ell*base.coins) t).castAdd (ell*c)))
  | .auth => Circuit.muxWords
      (Circuit.select (fun _ : Fin 1 => ((authIndex base ell t q).castAdd (coins base ell t)).castAdd
        (CacheAccess.outputWidth ell (valueWidth base ell t) q)))
      (Circuit.select (fun i => valueIndex base ell t q .auth
        ((OracleBundle.authTrueIndex (ell*base.coins) t i).castAdd (ell*c))))
      (Circuit.select (fun i => valueIndex base ell t q .auth
        ((OracleBundle.authFalseIndex (ell*base.coins) t i).castAdd (ell*c))))

def stateCircuit {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) (op : Domain) :
    Circuit (carrierWidth base ell t q op) (stateWidth base ell t (q+1)) :=
  Circuit.select (Fin.addCases (retainedPubIndex base ell t q op) (retainedRowsIndex base ell t q op))

def primitive {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) (op : Domain) :
    Primitive (inputWidth base ell t q op) (replyWidth (ell*base.coins) t op+stateWidth base ell t (q+1)) :=
  ⟨coins base ell t,(carrier base ell t q op).comp ((replyCircuit base ell t q op).fanout (stateCircuit base ell t q op))⟩

def selected {p c ell t q : Nat} (base : Primitive (p+1) c) (e : Bool) (pub : Bits p) (seed : Bits ell)
    (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t))
    (packet : Bits (CachedRowFactory.bundleWidth base ell t)) : Bits (valueWidth base ell t) :=
  CacheAccess.reply e seed (CachedRowFactory.value base pub seed packet) rows

def output {p c ell t q : Nat} (base : Primitive (p+1) c) (op : Domain) (e : Bool)
    (pub : Bits p) (seed : Bits ell) (masked : Bool) (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t))
    (packet : Bits (CachedRowFactory.bundleWidth base ell t)) :
    Bits (replyWidth (ell*base.coins) t op+stateWidth base ell t (q+1)) :=
  let chosen := selected base e pub seed rows packet
  Fin.append (projection base op masked chosen) (Fin.append pub
    (EncodedOracleDAG.Circuit.flattenBundle (fun i => CacheCircuit.encodeRow
      (CacheTransition.appendRows rows (e,seed,chosen) i))))

theorem factory_input {p c ell t q : Nat} (base : Primitive (p+1) c) (op : Domain) (e : Bool)
    (pub : Bits p) (seed : Bits ell) (masked : Bool) (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t))
    (packet : Bits (CachedRowFactory.bundleWidth base ell t)) (synth : Bits 1) :
    Fin.append (PublicOracleWiring.input base op e pub seed masked rows) (Fin.append packet synth) ∘ factoryLabels base ell t q op =
      Fin.append (Fin.append pub seed) packet := by
  have hp := congrFun (input_pub base op e pub seed masked rows)
  have hk := congrFun (input_key base op e pub seed masked rows)
  simp only [Function.comp_apply] at hp hk
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp only [factoryLabels,Function.comp_apply,
      Fin.addCases_left,Fin.addCases_right,Fin.append_left,Fin.append_right,hp,hk]
  · simp [factoryLabels]

theorem generate_encoded {p c ell t q : Nat} (base : Primitive (p+1) c) (op : Domain) (e : Bool)
    (pub : Bits p) (seed : Bits ell) (masked : Bool) (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t))
    (packet : Bits (CachedRowFactory.bundleWidth base ell t)) (synth : Bits 1) :
    (generate base ell t q op).eval (Fin.append (PublicOracleWiring.input base op e pub seed masked rows) (Fin.append packet synth)) =
      Fin.append (Fin.append (PublicOracleWiring.input base op e pub seed masked rows) (Fin.append packet synth))
        (CachedRowFactory.value base pub seed packet) := by
  simp only [generate,Circuit.eval_fanout,Circuit.eval_select,Function.comp_id,Circuit.eval_relabel]
  rw [factory_input base op e pub seed masked rows packet synth]
  exact congrArg (Fin.append _) (CachedRowFactory.primitive_run base pub seed packet)

theorem cache_input {p c ell t q : Nat} (base : Primitive (p+1) c) (op : Domain) (e : Bool)
    (pub : Bits p) (seed : Bits ell) (masked : Bool) (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t))
    (packet : Bits (CachedRowFactory.bundleWidth base ell t)) (synth : Bits 1) :
    Fin.append (Fin.append (PublicOracleWiring.input base op e pub seed masked rows) (Fin.append packet synth))
      (CachedRowFactory.value base pub seed packet) ∘ cacheLabels base ell t q op =
      Fin.append (CacheAccess.input e seed (CachedRowFactory.value base pub seed packet) rows) synth := by
  have hk := congrFun (input_key base op e pub seed masked rows)
  have hr := congrFun (input_rows base op e pub seed masked rows)
  simp only [Function.comp_apply] at hk hr
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [cacheLabels,Function.comp_apply,Fin.addCases_left,Fin.append_left,
        input_enable,CacheAccess.input]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [cacheLabels,Function.comp_apply,Fin.addCases_left,Fin.addCases_right,
          Fin.append_left,Fin.append_right,hk,CacheAccess.input,CacheCircuit.encodeInput]
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp only [cacheLabels,Function.comp_apply,
          Fin.addCases_left,Fin.addCases_right,Fin.append_left,Fin.append_right,hr,
          CacheAccess.input,CacheCircuit.encodeInput]
  · simp [cacheLabels]

theorem process_encoded {p c ell t q : Nat} (base : Primitive (p+1) c) (op : Domain) (e : Bool)
    (pub : Bits p) (seed : Bits ell) (masked : Bool) (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t))
    (packet : Bits (CachedRowFactory.bundleWidth base ell t)) (synth : Bits 1) :
    (process base ell t q op).eval (Fin.append (PublicOracleWiring.input base op e pub seed masked rows) (Fin.append packet synth)) =
      CacheAccess.output e seed (CachedRowFactory.value base pub seed packet) rows := by
  rw [process,Circuit.eval_comp,Circuit.eval_comp,generate_encoded,Circuit.eval_select,cache_input]
  exact CacheAccess.primitive_encoded_run e seed _ rows synth

def view {p c ell t q : Nat} (base : Primitive (p+1) c) (op : Domain) (e : Bool)
    (pub : Bits p) (seed : Bits ell) (masked : Bool) (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t))
    (packet : Bits (CachedRowFactory.bundleWidth base ell t)) (synth : Bits 1) : Bits (carrierWidth base ell t q op) :=
  Fin.append (Fin.append (PublicOracleWiring.input base op e pub seed masked rows) (Fin.append packet synth))
    (CacheAccess.output e seed (CachedRowFactory.value base pub seed packet) rows)

theorem view_value {p c ell t q : Nat} (base : Primitive (p+1) c) (op : Domain) (e : Bool)
    (pub : Bits p) (seed : Bits ell) (masked : Bool) (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t))
    (packet : Bits (CachedRowFactory.bundleWidth base ell t)) (synth : Bits 1) :
    view base op e pub seed masked rows packet synth ∘ valueIndex base ell t q op = selected base e pub seed rows packet := by
  funext i
  simp [view,valueIndex,CacheAccess.output,selected]

theorem view_pub {p c ell t q : Nat} (base : Primitive (p+1) c) (op : Domain) (e : Bool)
    (pub : Bits p) (seed : Bits ell) (masked : Bool) (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t))
    (packet : Bits (CachedRowFactory.bundleWidth base ell t)) (synth : Bits 1) :
    view base op e pub seed masked rows packet synth ∘ retainedPubIndex base ell t q op = pub := by
  funext i
  simp only [view,retainedPubIndex,Function.comp_apply,Fin.append_left]
  exact congrFun (input_pub base op e pub seed masked rows) i

theorem view_rows {p c ell t q : Nat} (base : Primitive (p+1) c) (op : Domain) (e : Bool)
    (pub : Bits p) (seed : Bits ell) (masked : Bool) (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t))
    (packet : Bits (CachedRowFactory.bundleWidth base ell t)) (synth : Bits 1) :
    view base op e pub seed masked rows packet synth ∘ retainedRowsIndex base ell t q op =
      EncodedOracleDAG.Circuit.flattenBundle (fun i => CacheCircuit.encodeRow
        (CacheTransition.appendRows rows (e,seed,selected base e pub seed rows packet) i)) := by
  have hc := CacheTransition.chronological_flatten (fun i => CacheCircuit.encodeRow (rows i))
    (CacheCircuit.encodeRow (e,seed,selected base e pub seed rows packet))
  have he : (fun i => CacheCircuit.encodeRow (CacheTransition.appendRows rows
      (e,seed,selected base e pub seed rows packet) i)) = Fin.lastCases
      (CacheCircuit.encodeRow (e,seed,selected base e pub seed rows packet)) (fun i => CacheCircuit.encodeRow (rows i)) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [CacheTransition.appendRows]
  rw [he]
  funext i
  simp only [view,retainedRowsIndex,Function.comp_apply,Fin.append_right,CacheAccess.output]
  exact congrFun hc i

theorem view_auth {p c ell t q : Nat} (base : Primitive (p+1) c) (e : Bool)
    (pub : Bits p) (seed : Bits ell) (masked : Bool) (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t))
    (packet : Bits (CachedRowFactory.bundleWidth base ell t)) (synth : Bits 1) :
    view base .auth e pub seed masked rows packet synth
      (((authIndex base ell t q).castAdd (coins base ell t)).castAdd
        (CacheAccess.outputWidth ell (valueWidth base ell t) q)) = masked := by
  simp only [view,Fin.append_left]
  exact input_auth base e pub seed masked rows

theorem reply_encoded {p c ell t q : Nat} (base : Primitive (p+1) c) (op : Domain) (e : Bool)
    (pub : Bits p) (seed : Bits ell) (masked : Bool) (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t))
    (packet : Bits (CachedRowFactory.bundleWidth base ell t)) (synth : Bits 1) :
    (replyCircuit base ell t q op).eval (view base op e pub seed masked rows packet synth) =
      projection base op masked (selected base e pub seed rows packet) := by
  have hv := congrFun (view_value base op e pub seed masked rows packet synth)
  simp only [Function.comp_apply] at hv
  cases op with
  | coins =>
    funext i
    simp only [replyCircuit,Circuit.eval_select,Function.comp_apply,hv,projection,
      CachedRowFactory.decodeBundle,OracleBundle.decode]
  | confirm =>
    funext i
    simp only [replyCircuit,Circuit.eval_select,Function.comp_apply,hv,projection,
      CachedRowFactory.decodeBundle,OracleBundle.decode]
  | pad =>
    funext i
    simp only [replyCircuit,Circuit.eval_select,Function.comp_apply,hv,projection,
      CachedRowFactory.decodeBundle,OracleBundle.decode]
  | auth =>
    rw [replyCircuit,Circuit.eval_muxWords]
    have hm : (Circuit.select (fun _ : Fin 1 => ((authIndex base ell t q).castAdd (coins base ell t)).castAdd
        (CacheAccess.outputWidth ell (valueWidth base ell t) q))).eval (view base .auth e pub seed masked rows packet synth) 0 = masked :=
      view_auth base e pub seed masked rows packet synth
    rw [hm]
    cases masked <;> funext i <;> simp only [Bool.false_eq_true,↓reduceIte,Circuit.eval_select,
      Function.comp_apply,hv,projection,CachedRowFactory.decodeBundle,OracleBundle.decode]

theorem state_encoded {p c ell t q : Nat} (base : Primitive (p+1) c) (op : Domain) (e : Bool)
    (pub : Bits p) (seed : Bits ell) (masked : Bool) (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t))
    (packet : Bits (CachedRowFactory.bundleWidth base ell t)) (synth : Bits 1) :
    (stateCircuit base ell t q op).eval (view base op e pub seed masked rows packet synth) =
      Fin.append pub (EncodedOracleDAG.Circuit.flattenBundle (fun i => CacheCircuit.encodeRow
        (CacheTransition.appendRows rows (e,seed,selected base e pub seed rows packet) i))) := by
  have hp := congrFun (view_pub base op e pub seed masked rows packet synth)
  have hr := congrFun (view_rows base op e pub seed masked rows packet synth)
  simp only [Function.comp_apply] at hp hr
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [stateCircuit,Circuit.eval_select,Function.comp_apply,Fin.addCases_left,Fin.addCases_right,Fin.append_left,Fin.append_right,hp,hr]

/-- All four requested projections and the complete updated private state
are implemented by the actual NAND transition on every reserved raw packet. -/
theorem primitive_run {p c ell t q : Nat} (base : Primitive (p+1) c) (op : Domain) (e : Bool)
    (pub : Bits p) (seed : Bits ell) (masked : Bool) (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t))
    (packet : Bits (CachedRowFactory.bundleWidth base ell t)) (synth : Bits 1) :
    (primitive base ell t q op).run (PublicOracleWiring.input base op e pub seed masked rows) (Fin.append packet synth) =
      output base op e pub seed masked rows packet := by
  simp only [primitive,Primitive.run,Circuit.eval_comp,Circuit.eval_fanout,carrier,Circuit.eval_select,
    Function.comp_id,process_encoded]
  change Fin.append ((replyCircuit base ell t q op).eval (view base op e pub seed masked rows packet synth))
    ((stateCircuit base ell t q op).eval (view base op e pub seed masked rows packet synth)) = _
  rw [reply_encoded,state_encoded]
  rfl

theorem reply_gates {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) (op : Domain) :
    (replyCircuit base ell t q op).gates = if op = .auth then 8*t else 0 := by
  cases op <;> simp [replyCircuit,replyWidth]

theorem primitive_gates {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) (op : Domain) :
    (primitive base ell t q op).circuit.gates = ell*base.circuit.gates+
      (5+q*(7*ell+8*valueWidth base ell t+10)+2*valueWidth base ell t)+(if op = .auth then 8*t else 0) := by
  simp [primitive,carrier,process,generate,stateCircuit,reply_gates,
    CachedRowFactory.primitive_gates,CacheAccess.circuit_gates]

theorem primitive_law {p c ell t q : Nat} (base : Primitive (p+1) c) (op : Domain) (e : Bool)
    (pub : Bits p) (seed : Bits ell) (masked : Bool) (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) :
    (primitive base ell t q op).law (PublicOracleWiring.input base op e pub seed masked rows) =
      (uniform (Bits (CachedRowFactory.bundleWidth base ell t))).map
        (output base op e pub seed masked rows) := by
  apply eq_of_expect_eq
  intro test
  simp only [Primitive.law,expect_map]
  change (uniform (Bits (CachedRowFactory.bundleWidth base ell t+1))).expect
    (fun raw => test ((primitive base ell t q op).run (PublicOracleWiring.input base op e pub seed masked rows) raw)) = _
  rw [expect_uniform_append]
  simp only [primitive_run,expect_const]

def signature {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) : EncodedOracleDAG.Signature where
  Op := Domain
  finite := inferInstance
  inputArity := arity ell
  outputArity := replyWidth (ell*base.coins) t

def implementation {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) :
    StatefulBackend.Implementation (signature base ell t) (stateWidth base ell t) :=
  fun q op => primitive base ell t q op

end NuSeal.NativeCCA.PublicOracleCircuit
