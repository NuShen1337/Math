import Theoretical.Transfer.PositiveExactCoverAdapter

/-! The existing exact-cover normalizer is a public-index wiring map: every
output entry is either an input entry or one of the two literal constants.
The construction below is polymorphic in the entry type, and its evaluation
theorem identifies it with the actual integer normalizer. -/
namespace NuSeal.Exploration.FixedNormalizationWiring
open SourcePromise

def repeated {A : Type} (zero : A) {M J : Nat} (S : Fin M → Fin J → A) (t : Nat) :
    Fin (t * M) → Fin (t * J) → A := fun r c =>
  if (finProdFinEquiv.symm r).1 = (finProdFinEquiv.symm c).1 then
    S (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2 else zero

def zeroColumns {A : Type} (zero : A) {M J : Nat} (S : Fin M → Fin J → A) (z : Nat) :
    Fin M → Fin (J + z) → A := fun r => Fin.append (S r) (fun _ => zero)

def forced {A : Type} (zero one : A) {M J : Nat} (S : Fin M → Fin J → A) (d : Nat) :
    Fin (M + d) → Fin (J + d) → A :=
  Fin.append (zeroColumns zero S d)
    (fun r => Fin.append (fun _ => zero) (fun c => if c = r then one else zero))

def duplicateRows {A : Type} {M J : Nat} (S : Fin M → Fin J → A)
    (w : Nat) (hM : 0 < M) : Fin (M + w) → Fin J → A :=
  Fin.append S (fun _ => S ⟨0, hM⟩)

def castMatrix {A : Type} {M J R T : Nat} (S : Fin M → Fin J → A)
    (hJ : J = R) (hM : M = T) : Fin T → Fin R → A :=
  fun r c => S (Fin.cast hM.symm r) (Fin.cast hJ.symm c)

def square {A : Type} (zero : A) {M J : Nat} (S : Fin M → Fin J → A)
    (R : Nat) (hM : 0 < M) (hMR : M ≤ R) (hJR : J ≤ R) : Fin R → Fin R → A :=
  castMatrix (duplicateRows (zeroColumns zero S (R - J)) (R - M) hM)
    (Nat.add_sub_of_le hJR) (Nat.add_sub_of_le hMR)

def normalize {A : Type} (zero one : A) {M J : Nat} (S : Fin M → Fin J → A)
    (K : Nat) (hK : 0 < K) (hM : 0 < M) :
    Fin (normalizationIndex M J K ^ 2) → Fin (normalizationIndex M J K ^ 2) → A :=
  let h := normalization_dimensions M J K hK hM
  square zero
    (forced zero one (repeated zero S (normalizationCopies M J))
      (normalizationSingletons M J K))
    (normalizationIndex M J K ^ 2) h.1 h.2.1 h.2.2

theorem eval_repeated {A : Type} (eval : A → Int) (zero : A) (hz : eval zero = 0)
    {M J : Nat} (S : Fin M → Fin J → A) (t : Nat) :
    (fun r c => eval (repeated zero S t r c)) =
      SourcePromise.repeatedMatrix (fun r c => eval (S r c)) t := by
  funext r c
  unfold repeated SourcePromise.repeatedMatrix
  split <;> simp_all

theorem eval_zeroColumns {A : Type} (eval : A → Int) (zero : A) (hz : eval zero = 0)
    {M J : Nat} (S : Fin M → Fin J → A) (z : Nat) :
    (fun r c => eval (zeroColumns zero S z r c)) =
      SourcePromise.zeroColumns (fun r c => eval (S r c)) z := by
  funext r c
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
    simp [zeroColumns, SourcePromise.zeroColumns, hz]

theorem eval_forced {A : Type} (eval : A → Int) (zero one : A)
    (hz : eval zero = 0) (ho : eval one = 1)
    {M J : Nat} (S : Fin M → Fin J → A) (d : Nat) :
    (fun r c => eval (forced zero one S d r c)) =
      SourcePromise.forcedSingletons (fun r c => eval (S r c)) d := by
  funext r c
  refine Fin.addCases (fun r => ?_) (fun r => ?_) r
  · simpa only [forced, SourcePromise.forcedSingletons, Fin.append_left] using
      congrFun (congrFun (eval_zeroColumns eval zero hz S d) r) c
  · refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · simp [forced, SourcePromise.forcedSingletons, hz]
    · simp only [forced, SourcePromise.forcedSingletons, Fin.append_right]
      split <;> simp_all

theorem eval_duplicateRows {A : Type} (eval : A → Int)
    {M J : Nat} (S : Fin M → Fin J → A) (w : Nat) (hM : 0 < M) :
    (fun r c => eval (duplicateRows S w hM r c)) =
      SourcePromise.duplicateRows (fun r c => eval (S r c)) w hM := by
  funext r c
  refine Fin.addCases (fun r => ?_) (fun r => ?_) r <;>
    simp [duplicateRows, SourcePromise.duplicateRows]

theorem eval_castMatrix {A : Type} (eval : A → Int)
    {M J R T : Nat} (S : Fin M → Fin J → A) (hJ : J = R) (hM : M = T) :
    (fun r c => eval (castMatrix S hJ hM r c)) =
      SourcePromise.castMatrix (fun r c => eval (S r c)) hJ hM := rfl

theorem eval_square {A : Type} (eval : A → Int) (zero : A) (hz : eval zero = 0)
    {M J : Nat} (S : Fin M → Fin J → A)
    (R : Nat) (hM : 0 < M) (hMR : M ≤ R) (hJR : J ≤ R) :
    (fun r c => eval (square zero S R hM hMR hJR r c)) =
      SourcePromise.squarePadding (fun r c => eval (S r c)) R hM hMR hJR := by
  unfold square SourcePromise.squarePadding
  rw [eval_castMatrix, eval_duplicateRows, eval_zeroColumns eval zero hz]

/-- Exact commutation with the real normalizer, for arbitrary entry symbols. -/
theorem eval_normalize {A : Type} (eval : A → Int) (zero one : A)
    (hz : eval zero = 0) (ho : eval one = 1)
    {M J : Nat} (S : Fin M → Fin J → A)
    (K : Nat) (hK : 0 < K) (hM : 0 < M) :
    (fun r c => eval (normalize zero one S K hK hM r c)) =
      SourcePromise.normalizedExactCover (fun r c => eval (S r c)) K hK hM := by
  unfold normalize SourcePromise.normalizedExactCover SourcePromise.normalizedRectangular
  rw [eval_square eval zero hz, eval_forced eval zero one hz ho, eval_repeated eval zero hz]

end NuSeal.Exploration.FixedNormalizationWiring
