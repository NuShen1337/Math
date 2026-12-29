import BoundaryDomains

/-! Small instances exercising all three volume imports. -/

open BoundaryDomains BoundaryDomains.Bounds
open scoped Matrix Matrix.Norms.L2Operator ENat

namespace Audit

-- A nonempty test has a real change at the boundary z = 1.
example (F : Coeff) : optimum F (fun u v : Bool => u ≠ v) 3 (1/2) = 1 :=
  single_edge F (by decide) (by norm_num) (by norm_num)

example (F : Coeff) : optimum F (fun u v : Bool => u ≠ v) 3 1 = 2 := by
  simpa using all_one F (fun u v : Bool => u ≠ v) (show 0 < 3 by decide) le_rfl

example : cost .rational (fun u v : Bool => u ≠ v) 0 (3/2) = ⊤ := by
  apply cost_eq_top_iff.mpr
  intro d h
  have hs := (reaches_iff h.1 (le_refl (0:ℝ))).mp h
  rw [single_edge _ h.1 le_rfl zero_lt_one] at hs
  norm_num at hs

-- Three singleton components fill the same one-dimensional space.
private def point : SimpleGraph Unit := ⊥

private theorem point_hit : Reaches .rational point.Adj 0 1 1 := by
  apply (reaches_iff one_pos le_rfl).mpr
  change 1 ≤ optimum .rational (fun _ _ : Unit => False) 1 0
  rw [edgeless _ one_pos le_rfl]
  simp

example : Minimum .rational ((point ⊕g point) ⊕g point).Adj 0 3 1 := by
  constructor
  · have h := combine (combine point_hit point_hit) point_hit
    norm_num at h
    exact h
  · exact fun _ h => h.1

example : WindowTransfer point (attachStar point () 2) 2 1 (1/2) := by
  simpa using star_transfer point () (show 0 < 2 by decide)

-- Even when r = 1, the hard zero block forces two independent columns.
private theorem two_clusters : ClusterTests (fun _ : Fin 2 => ∅) 0 0 := by
  constructor
  · decide
  · exact le_rfl
  · exact le_rfl
  · simp
  · simp
  · intro i f
    have hu : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    rcases hu i with rfl | rfl
    · rw [show partners (0 : Fin 2) = {1} by decide]
      simp
    · rw [show partners (1 : Fin 2) = {0} by decide]
      simp

example {m : ℕ} (X : Fin 2 → Fin 2 → Block ℝ m 1)
    (h : ∀ i j, i ≠ j → (X i j)ᴴ * X i j = 1)
    (hz : ∀ i j, i ≠ j → (X i j)ᴴ * X j i = 0) : 2 ≤ m := by
  have hl := two_clusters.gram_lower X one_pos (le_refl (0:ℝ)) h (by simp) hz
  norm_num at hl
  exact_mod_cast hl

example : ∃ Y : Frames ℂ 4 (fun _ : Fin 2 => 1), Ortho Y ∧ cross Y (0,1) = 0 := by
  let X : Frames ℂ (2*1) (fun _ : Fin 2 => 1) := standardFrame ℂ 1
  have h : Ortho X := fun i => by simpa using (standardFrame_cross ℂ 1 i i)
  obtain ⟨Y,θ,hy,ha⟩ := common_frames (m := 4) X h (fun _ => Finset.univ)
    {(0,1)} (by simp [Covers]) (by simp [load])
  refine ⟨Y,hy,?_⟩
  rw [(ha (0,1) (Finset.mem_singleton_self _)).2.2]
  have he : cross X (0,1) = 0 := by
    simpa [cross,X] using (standardFrame_cross ℂ 1 (0 : Fin 2) 1)
  rw [he,smul_zero]

-- Complex coefficients range over all entries. The other branches impose
-- genuine restrictions, even for one scalar.
example (z : ℂ) : Coeff.complex.admits z := by simp [Coeff.admits]

example : ¬ Coeff.real.admits Complex.I := by simp [Coeff.admits]

example : ¬ Coeff.rational.admits Complex.I := by
  rintro ⟨q, h⟩
  have hi := congrArg Complex.im h
  simp at hi

-- A leaf meets the center. Two distinct leaves do not meet each other.
example : (attachStar point () 2).Adj (.inr none) (.inr (some 0)) := by
  simp [attachStar]

example : ¬ (attachStar point () 2).Adj (.inr (some 0)) (.inr (some 1)) := by
  simp [attachStar]

-- Omitting any one of the cyclic identifications must change the domain.
example : ¬ RootTable.Links (1 : RootTable.Table 1) (fun _ => -1) 1 := by
  intro h
  have he := congrArg (fun x : (Square 1)ˣ => x.val 0 0) (h.1 1)
  norm_num at he

example : RootTable.unitLoss (1 : RootTable.Table 7) 1 1 1 = 7 :=
  RootTable.constant_cost

-- The bounded variable can equal its inverse. The lower bound excludes x + x = x.
example : FiniteTest.Solvable (fun _ : Unit => FiniteTest.Clause.inv () ()) := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro i
    norm_num
  · intro i
    exact one_mul (1 : ℝ)

example : ¬ FiniteTest.Solvable (fun _ : Unit => FiniteTest.Clause.plus () () ()) := by
  rintro ⟨x, hx, h⟩
  have he : x () + x () = x () := h ()
  linarith [(hx ()).1]

-- Even an empty loop must spend a step checking its guard.
example : Counter.Exec (Counter.clear 0) (fun _ => 0) (fun _ => 0) 1 [] :=
  .done rfl

example (p : Counter.Cmd) (s t : Counter.File) (w : List Controller.Action) :
    ¬ Counter.Exec p s t 0 w :=
  fun h => (Nat.lt_irrefl 0) h.steps

-- A posted count alone cannot certify a missing request.
example : ¬ Controller.Spelling (fun _ => ⟨true, true, .pause⟩) 0 0 0
    (fun r => r = .square 0) := by
  intro h
  obtain ⟨j, _, hj, _⟩ := (h.exactRows (.square 0)).mp rfl
  change Controller.Request.skip = .square 0 at hj
  cases hj

example (E : ℕ → Prop) (i : ℕ) : Discount.interlace E (2*i) := by
  left
  omega

example (E : ℕ → Prop) (i : ℕ) (h : ¬ E i) :
    ¬ Discount.interlace E (2*i+1) :=
  fun hb => h ((Discount.odd E i).mp hb)

-- With names 0, 0, 1 the second occurrence of 0 has no separate row.
example (q : ℕ → ℕ → Prop) (h : q 1 0) : ¬ Bounded.firstVisit q 1 :=
  fun hf => hf 0 (by decide) h

example (q : ℕ → ℕ → Prop) (h : q 1 0) (h0 : ¬ q 2 0) (h1 : ¬ q 2 1) :
    Bounded.labelCount q 3 = 2 ∧ Bounded.labelAt q 3 1 = 2 := by
  have ha : Bounded.firstVisit q 0 := fun _ ht => by omega
  have hb : ¬ Bounded.firstVisit q 1 := fun hf => hf 0 (by decide) h
  have hc : Bounded.firstVisit q 2 := by
    intro i hi
    interval_cases i
    · exact h0
    · exact h1
  have he : Bounded.labelCount q 2 = 1 := by
    rw [Bounded.labelCount_succ, Bounded.labelCount_succ, ite_eq_right hb, ite_eq_left ha]
    simp [Bounded.labelCount]
  constructor
  · rw [Bounded.labelCount_succ, he, ite_eq_left hc]
  · exact he ▸ hc.label_eq (by decide : 2 < 3)

-- The three explicit proposition arguments encode the branch of a decision problem.
example : Saturation.capValue 1 (0 = 0) = 8 ∧ Saturation.capValue 1 (0 = 1) = 5 := by
  norm_num [Saturation.capValue]

example {V : Type} [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    ¬ (Saturation.Saturated G m (0 = 0) ∧ Saturation.Saturated G m (0 = 1)) := by
  rintro ⟨yes,no⟩
  have hx := (yes.2.2.2.1 rfl).2
  have hy := no.2.2.2.2 (by decide)
  exact (ne_of_lt hy) hx

example {V : Type} [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    ¬ (Saturation.Constant G m (0 = 0) ∧ Saturation.Constant G m (0 = 1)) := by
  rintro ⟨yes,no⟩
  obtain ⟨d,hd,hs⟩ := yes.yes rfl
  have h := optimum_le_envelope .complex G.Adj hd (le_refl (0:ℝ))
  have ht := no.no (by decide) 0 le_rfl (by simp)
  linarith

-- The two clauses use the same variable three times, with opposite or equal signs.
private def repeated (b : Bool) : ThreeCNF.Formula :=
  ⟨2,fun i => ([false,true,false], if i.val < 3 then true else b)⟩

example : ThreeCNF.satisfiable (repeated true) := by
  exact ⟨fun _ => true,fun _ => ⟨0,by simp [repeated]⟩⟩

example : ¬ ThreeCNF.satisfiable (repeated false) := by
  rintro ⟨f,hf⟩
  obtain ⟨i,hi⟩ := hf (0 : Fin 2)
  obtain ⟨j,hj⟩ := hf (1 : Fin 2)
  have hp : f [false,true,false] = true := by
    fin_cases i <;> exact hi
  have hn : f [false,true,false] = false := by
    fin_cases j <;> exact hj
  exact Bool.noConfusion (hp.symm.trans hn)

example : ThreeCNF.edgeBit (repeated false) (0 : Fin 6) (5 : Fin 6) = true := by decide

example : ThreeCNF.edgeBit (repeated true) (0 : Fin 6) (5 : Fin 6) = false := by decide

example : Flips.alternation (Flips.rules (Fintype.card Magic.Vertex))
    (Flips.output (Flips.labelGraph Magic.graph)) = 10 ∧
    Flips.projective .rational (Flips.rules (Fintype.card Magic.Vertex))
      (Flips.output (Flips.labelGraph Magic.graph)) 4 = 12 := by
  obtain ⟨_,_,_,ha,_,hp,_⟩ := Magic.square_clock .rational
  exact ⟨ha,hp⟩

-- A threshold on an arbitrary graph is translated by one machine without ETR-INV.
example (real : Bool) :
    ∃ M : Turing.TM2ComputableInPolyTime FiniteTest.graphCode EtrInput.text
      (EtrInput.rewrite ∘ FiniteTest.fixedFormula real), ∀ i, Finite (M.tm.Γ i) :=
  (EtrInput.single_formula real).1

-- A conjunction with no clauses differs from a conjunction containing an empty clause.
example : ThreeCNF.satisfiable (ThreeCNF.pad []) :=
  (ThreeCNF.pad_iff _).mpr ⟨fun _ => false,by simp⟩

example : ¬ ThreeCNF.satisfiable (ThreeCNF.pad [.empty]) := by
  rw [ThreeCNF.pad_iff]
  simp [ThreeCNF.shortSAT,ThreeCNF.literals]

example : (ThreeCNF.graph (ThreeCNF.pad [.empty])).n = 6 := by decide

-- A zero pivot may be skipped only when its row vanishes.
example : Schur.check !![0,0;0,1] = true := by decide +kernel

example : Schur.check !![0,1;1,0] = false := by decide +kernel

-- Changing only the imaginary part changes semidefiniteness.
example : Schur.inspect (!![1,0;0,1], !![0,1;-1,0]) (List.finRange 2) = true := by decide +kernel

example : Schur.inspect (!![1,0;0,1], !![0,2;-2,0]) (List.finRange 2) = false := by decide +kernel

-- No row of projections on a positive-dimensional space can sum over an empty target.
example (F : Coeff) (P : Table (Unit × Empty) 1) :
    ¬ Oracular.Map F (⊥ : SimpleGraph Unit) (⊥ : SimpleGraph Empty) P := by
  intro h
  have hz := h.complete ()
  simp at hz

-- Neither an empty order nor equality at the requested threshold is a strict margin.
example (x : Effective.RationalWindow) (t : ℚ) (a : FiniteTest.Container) :
    ¬ Effective.marginTest (x,0,t,a) := fun h => (lt_irrefl 0) h.1

example (x : Effective.RationalWindow) (d : ℕ) (a : FiniteTest.Container) :
    ¬ Effective.marginTest (x,d,x.2.2.2,a) := fun h => (lt_irrefl _) h.2.2.1

-- The unit survives passage to the quotient even at constant order one.
example : ¬ Along.negligible Filter.atTop (1 : Along.Family fun _ => 1) := by
  intro h
  change Filter.Tendsto (fun _ : ℕ => Program.hsSquare (1 : Square 1)) _ _ at h
  simp [Program.hsSquare] at h

-- At the strict two-thirds cut neither bit is accepted.
example : Digit.check (fun _ => 3) 0 0 0 ∧ Digit.check (fun _ => 3) 3 1 0 := by
  norm_num [Digit.check,Digit.residue,Digit.segment]

example (mask : ℕ) : ¬ Digit.check (fun _ => 3) 2 mask 0 := by
  norm_num [Digit.check,Digit.residue,Digit.segment]

example (D : Binary.Questions Unit Unit) (F : Coeff) :
    ¬ Binary.Model D F (0 : Table Unit 1) := by
  intro h
  have hz := (h.operator ()).square
  simp at hz

example : Phase.gaussian 2 6 2 = 651 := by decide +kernel

-- The support cannot shrink below zero.
example : ¬ Reduction.supportStep (0 : selfAdjoint (Block ℂ 1 1)) 0 := by
  rintro ⟨_,H,_,_,_,_,_,_,h,_⟩
  have hx : (0 : selfAdjoint (Block ℂ 1 1)).val.rank = 0 := Matrix.rank_zero
  exact (Nat.not_lt_zero _) (h.trans_eq hx)

-- A single witness must respect both caps. Different minimizing witnesses do not suffice.
private def oppositeCosts : Experiment Bool :=
  ⟨fun i => if i then 2 else 1,fun _ => 0,fun _ => 1⟩

private def oppositeDenominator (i : Bool) : ℕ := if i then 1 else 2

example : ¬ oppositeCosts.meets oppositeDenominator 0 1 1 1 := by
  rintro ⟨_,_,i,h,k,_⟩
  cases i
  · exact (by decide : ¬ (2:ℕ) ≤ 1) k
  · norm_num [oppositeCosts] at h

example : oppositeCosts.efficient oppositeDenominator 0 1 1 2 := by
  refine ⟨⟨by decide,by decide,false,by norm_num [oppositeCosts,oppositeDenominator]⟩,?_⟩
  rintro i j hi _ ⟨hp,_,u,hu,hj,_⟩
  refine ⟨hp,?_⟩
  cases u
  · exact hj
  · have h' : (i:ℝ) ≤ 1 := by exact_mod_cast hi
    norm_num [oppositeCosts] at hu
    linarith

example : ¬ oppositeCosts.efficient oppositeDenominator 0 1 2 2 := by
  intro h
  have hx : oppositeCosts.meets oppositeDenominator 0 1 1 2 :=
    ⟨by decide,by decide,false,by norm_num [oppositeCosts,oppositeDenominator]⟩
  exact (by decide : ¬ (2:ℕ) ≤ 1) (h.2 1 2 (by decide) le_rfl hx).1

example {V : Type} {n : ℕ} {r : V → ℕ} (E : V → V → Prop)
    (e : (Σ v, Fin (r v)) ≃ Fin n) (X : Square n) (t : ℝ) :
    ¬ Spectral.DiagonalTest E e X t (n+1) := fun h => Nat.not_succ_le_self n h.2.2.1

example : Loss.lineEdge false true ∧ ¬ Loss.lineEdge true false := by
  simp [Loss.lineEdge]

-- Inconsistent real samples, a point outside its interval and nonreal entries cannot certify a frame.
example : ¬ FrameCode.Approximates (fun _ => 0) 1 := by
  intro h
  have h' := h 1
  norm_num [FrameCode.tolerance] at h'

example : ¬ FrameCode.Oriented (Isolator.linear 0) 2 := by
  intro h
  have h' := h.1.inside.2
  norm_num [Isolator.linear] at h'

example (x : FrameCode.Grid 1 1) :
    ¬ FrameCode.Records x (fun _ _ => Complex.I : Block ℂ 1 1) := by
  intro h
  have h' := (h 0 0).1
  simp at h'

example : ¬ FrameCode.Input (fun _ _ => Isolator.linear 0) (fun _ _ => 2 : Square 1) := by
  intro h
  have h' := (h 0 0).2.1.inside.2
  norm_num [Isolator.linear] at h'

example : FrameCode.Ready 0 (fun _ _ _ => 0 : FrameCode.Grid 1 1) := by
  refine ⟨Encodable.encode (Fin.elim0 : FrameCode.Trail 1 0),?_⟩
  simp [FrameCode.trial,FrameCode.sweep]

example : ¬ FrameCode.Ready 1 (fun _ _ _ => 0 : FrameCode.Grid 1 1) := by
  rintro ⟨n,h⟩
  unfold FrameCode.trial at h
  cases he : Encodable.decode (α := FrameCode.Trail 1 1) n with
  | none => simp [he] at h
  | some t =>
    have hx : ¬ 0 < FrameCode.lower (fun _ => 0) (t 0).2 := by
      simp [FrameCode.lower,FrameCode.tolerance]
      positivity
    simp [he,FrameCode.sweep,hx] at h

-- A computable graph and cap alone do not give the halting alternative.
example (G : Effective.Graph) :
    let F : Effective.Samples := ⟨fun _ => G, fun _ => 0⟩
    Effective.Uniform F ∧ ¬ Effective.Separated F := by
  refine ⟨⟨Effective.Run.const G, Effective.Run.const 0⟩, fun h => ?_⟩
  exact (Nat.lt_irrefl 0) (h.witness 0).cap_pos

-- Twice the identity has a nonzero kernel after the shift by two.
example : ¬ RankCost.ExpansionBound ((2:ℂ) • (1 : Square 1)) 0 := by
  intro h
  have hp := h (RingEquiv.refl ℂ) 2 (by norm_num)
  have he : (RingEquiv.refl ℂ).toRingHom.mapMatrix ((2:ℂ) • (1 : Square 1)) =
      (2:ℂ) • (1 : Square 1) := by ext; rfl
  rw [he, RankCost.shifted, sub_self] at hp
  simp at hp

-- A row cannot pay twice the matrix order at every accuracy.
example {V : Type} (F : Coeff) (f : ℕ → Controller.Op V) (T : ℕ → ℕ) (s : ℝ) :
    ¬ Controller.Supplies F f T (fun _ => 2) s := by
  intro h
  obtain ⟨d, hd, all⟩ := h 0 (1/2) (by norm_num)
  obtain ⟨g, hg⟩ := all d hd (dvd_refl _)
  have hread := hg.read
  have hr : (Controller.earned f (Controller.start T 0) g (Controller.duration T 0)).rank ≤ d :=
    (Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin _)
  have hreal := (div_le_one (by positivity : (0:ℝ) < d)).mpr (Nat.cast_le.mpr hr)
  exact (by norm_num : ¬ ((2:ℝ)-1/2 ≤ 1)) (hread.trans hreal)

-- II 2.3. A score shift of one on the same graph violates the build direction.
example : ¬ WindowTransfer point point 1 1 (1/2) := by
  intro h
  have v := (windowTransfer_iff_optima.mp h).2.2 .complex 1 one_pos 0 le_rfl (by norm_num)
  linarith [v.1]

-- III 6.2. A disconnected pair fails the scalar estimate at every constant.
private theorem no_cut_estimate (C : ℝ) : ¬ Poincare (Finset.univ : Finset Bool) ∅ C := by
  intro h
  have z := h (fun x => if x then 1 else 0)
  rw [show Finset.univ = ({true, false} : Finset Bool) by decide] at z
  norm_num at z

example : ¬ Expansion (Finset.univ : Finset Bool) ∅ (1/10) 20 := by
  intro h
  exact no_cut_estimate _ h.poincare

-- III 6.3. Only two actual ports and their matching are needed.
example {m r : ℕ} (hr : 0 < r) (P : ↥(off 2) → Block ℂ m m)
    (hp : ∀ x, IsProjection (P x) ∧ (P x).rank = r)
    (h : ∀ x y : ↥(off 2), x.val.swap = y.val → (P x * P y).trace = 0) :
    2*r ≤ m := by
  have hbound := projection_moment two_clusters.size two_clusters.constant
    two_clusters.endpoints two_clusters.count two_clusters.poincare hr
    (le_refl 0) (le_refl 0) P hp (by simp) (fun x y he => by simp [h x y he])
  norm_num at hbound
  exact_mod_cast hbound

-- III 8.1. Both singleton rows have degree zero. There is no scalar input.
open Bounds.Weighted in
example {m r : ℕ} (hr : 0 < r) (P : ↥(labels (k := 2) allPorts) → Block ℂ m m)
    (hp : ∀ x, IsProjection (P x) ∧ (P x).rank = r)
    (h : ∀ x y : ↥(labels (k := 2) allPorts), x.val.1 ≠ y.val.1 →
      mate x.val = y.val → (P x * P y).trace = 0) :
    2*r ≤ m := by
  have hbound := label_degree (T := fun _ => ∅) (by decide : 0 < 2) hr
    (whole_gram 2) (whole_parameters 2).1 (by norm_num) (whole_parameters 2).2.2
    (le_refl 0) (le_refl 0) (le_refl 0) (le_refl 0) (by simp) (by simp)
    (fun i hi => by rw [(complete_copies i).2] at hi; omega)
    (by simp) P hp (by simp) (fun x y hn he => by simp [h x y hn he])
  rw [(whole_parameters 2).2.1] at hbound
  norm_num at hbound
  exact_mod_cast (show (2:ℝ)*r ≤ m by linarith)

end Audit
