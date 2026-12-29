import Statement.Foundations.FiniteTestLoops.LoopFrame

/-! # Primitive computations and bounded aggregation -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem Quick.ext (hx : Quick S x) (he : ∀ a, x a = y a) : Quick S y := by
  rw [← funext he]
  exact hx

theorem Quick.const (c : ℕ) : Quick S (fun _ => c) :=
  ⟨.literal c,fun _ => rfl⟩

theorem Quick.length : Quick S (fun a => (S a).word.length) :=
  ⟨.length,fun _ => rfl⟩

theorem Quick.slot (j : ℕ) : Quick S (fun a => (S a).atSlot j) :=
  ⟨.slot j,fun _ => rfl⟩

theorem Quick.index : Quick (extend S) Prod.snd :=
  ⟨.slot 0,fun _ => rfl⟩

theorem Quick.read (hx : Quick S x) : Quick S (fun a => ((S a).atBit (x a)).toNat) := by
  obtain ⟨c,hc⟩ := hx
  exact ⟨.read c,fun a => by rw [Code.eval,hc]⟩

theorem Quick.gate (o : Op) (hx : Quick S x) (hy : Quick S y) :
    Quick S (fun a => o.apply (x a) (y a)) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  exact ⟨.gate o u v,fun a => by rw [Code.eval,hu,hv]⟩

theorem Quick.sum (hn : Quick S n) {h : A × ℕ → ℕ} (hh : Quick (extend S) h) :
    Quick S (fun a => ∑ i ∈ Finset.range (n a), h (a,i)) := by
  obtain ⟨u,hu⟩ := hn
  obtain ⟨v,hv⟩ := hh
  refine ⟨.total u v,fun a => ?_⟩
  rw [Code.eval,hu]
  exact Finset.sum_congr rfl fun i _ => hv (a,i)

theorem Quick.iter {m : A → ℕ} {step : (A × ℕ) × ℕ → ℕ} (hn : Quick S n)
    (hm : Quick S m) (hz : Quick S z) (hp : Quick (extend (extend S)) step) :
    Quick S (fun a => iterate (m a) (z a) (fun i j => step ((a,i),j)) (n a)) := by
  obtain ⟨u,hu⟩ := hn
  obtain ⟨v,hv⟩ := hm
  obtain ⟨w,hw⟩ := hz
  obtain ⟨p,he⟩ := hp
  refine ⟨.carry u v w p,fun a => ?_⟩
  rw [Code.eval,hu,hv,hw]
  congr 1
  funext i j
  exact he ((a,i),j)

end BoundaryDomains.Bounded
