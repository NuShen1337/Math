import Theoretical.Foundations.Oracle.NatRules

/-! # Decision procedures, branches and Boolean operations -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem Computes.flag_run (hp : Computes X p) : Run X (flag p) := by
  exact hp

theorem Computes.ext (hp : Computes X p) (e : ∀ a, p a ↔ q a) :
    Computes X q := by
  rw [← funext (fun a => propext (e a))]
  exact hp

theorem Computes.swap (hp : Computes Y p) (h : Run X Y) : Computes X p := by
  exact hp.flag_run.swap h

theorem Computes.lift (hp : Computes Zero p) : Computes X p := by
  exact hp.flag_run.lift

theorem Computes.comp {P : B → Prop} (h : Computes X P) (hf : Run X f) :
    Computes X (fun a => P (f a)) := by
  exact h.flag_run.comp hf

theorem Computes.codes : Computes X (fun i : ℕ => p (read i)) ↔ Computes X p := by
  exact Run.codes

theorem Computes.ite {h : A → B} [DecidablePred p]
    (hp : Computes X p) (hf : Run X f) (hh : Run X h) :
    Run X (fun a => if p a then f a else h a) := by
  have hs : Primrec₂ (fun i j : ℕ => if i = 0 then j.unpair.1 else j.unpair.2) :=
    Primrec.ite (Primrec.eq.comp .fst (.const 0))
      (Primrec.fst.comp (Primrec.unpair.comp .snd)) (Primrec.snd.comp (Primrec.unpair.comp .snd))
  obtain ⟨i,hi,si⟩ := hp.flag_run
  obtain ⟨j,hj,sj⟩ := hf
  obtain ⟨k,hk,sk⟩ := hh
  refine ⟨_, Raw.prim hs hi (hj.pair hk), fun n => ?_⟩
  have hn : i n = flag p (read n) := si n
  by_cases e : p (read n)
  · simpa [hn,flag,e] using sj n
  · simpa [hn,flag,e] using sk n

theorem Computes.not (hp : Computes X p) : Computes X (fun a => ¬p a) := by
  apply (hp.ite (.const 1) (.const (0:ℕ))).ext
  intro a
  by_cases h : p a <;> simp [flag,h]

theorem Computes.and (hp : Computes X p) (hq : Computes X q) :
    Computes X (fun a => p a ∧ q a) := by
  apply (hp.ite hq.flag_run (.const 1)).ext
  intro a
  by_cases h : p a <;> simp [flag,h]

theorem Computes.or (hp : Computes X p) (hq : Computes X q) :
    Computes X (fun a => p a ∨ q a) := by
  apply (hp.ite (.const 0) hq.flag_run).ext
  intro a
  by_cases h : p a <;> simp [flag,h]

theorem Computes.imp (hp : Computes X p) (hq : Computes X q) :
    Computes X (fun a => p a → q a) := by
  exact (hp.not.or hq).ext (fun _ => or_iff_not_imp_left.trans (by simp))

theorem Computes.iff (hp : Computes X p) (hq : Computes X q) :
    Computes X (fun a => p a ↔ q a) := by
  exact ((hp.imp hq).and (hq.imp hp)).ext (fun _ => iff_iff_implies_and_implies.symm)

theorem Computes.reject : Computes X (fun _ : A => False) := by
  apply (Run.const 1).ext
  intro a
  simp [flag]

omit [Alphabet B] [Alphabet C] in
theorem Computes.pair_eq {h f : A → B × C}
    (hl : Computes X (fun a => (f a).1 = (h a).1))
    (hr : Computes X (fun a => (f a).2 = (h a).2)) :
    Computes X (fun a => f a = h a) := by
  exact (hl.and hr).ext (fun _ => Prod.ext_iff.symm)

end BoundaryDomains.Effective
