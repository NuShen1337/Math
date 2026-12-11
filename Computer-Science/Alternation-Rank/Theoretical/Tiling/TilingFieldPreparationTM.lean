import Theoretical.Tiling.TilingFieldPreparationTMModel
import Theoretical.Tiling.TilingRuleInputTM
import Theoretical.Tiling.TilingLegalInput

namespace NPOracle.GridTiling.TilingFieldPreparationTM

open Turing StateTransition TilingTileSeedRecipe ThresholdEncoding

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (x y : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime step x (some y) n)

private theorem one {x y : Cfg} (h : step x = some y) : RunsIn x y 1 := ⟨⟨⟨1,h⟩,le_rfl⟩⟩
private theorem thenRun {x y z : Cfg} {p q : Nat} (a : RunsIn x y p) (b : RunsIn y z q) : RunsIn x z (p+q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q x y (some z) a b⟩
private theorem widen {x y : Cfg} {p q : Nat} (a : RunsIn x y p) (h : p ≤ q) : RunsIn x y q := by
  obtain ⟨a⟩ := a
  exact ⟨⟨a.toEvalsTo, a.steps_le_m.trans h⟩⟩

private def setWord (s : Frame) (k : WordSource) (xs : List Bool) : Frame := { s with words := Function.update s.words k xs }
private def setBasis (s : Frame) (k : CounterTerm) (xs : List Unit) : Frame := { s with basis := Function.update s.basis k xs }

local macro "prep_step" : tactic =>
  `(tactic| simp [step, ready, config, tapes, instructions, jump, readBool, readUnit, setWord, setBasis, TM2.step, TM2.stepAux] <;>
    funext k <;> cases k with
    | word k => cases k with
      | bound k => cases k <;> rfl
      | rule v => cases v <;> rfl
    | basis k => cases k with
      | half h => cases h <;> rfl
      | _ => rfl
    | _ => rfl)

private def beginFrame (s : Frame) : Frame :=
  setBasis { s with cornerFlag := s.cornerCount.head?.isNone :: s.cornerFlag } .one (() :: s.basis .one)

private theorem begin (s : Frame) : step (ready .start s) = some (ready (.width true) (beginFrame s)) := by
  unfold beginFrame
  prep_step

private def addWidth (s : Frame) (b : Bool) : Frame :=
  setBasis (setWord s (.bound .one) (b :: s.words (.bound .one))) .width (() :: s.basis .width)

private theorem width_cell (s : Frame) (first bit : Bool) (tail : List Bool) :
    step (ready (.width first) { s with widthBits := bit :: tail }) =
      some (ready (.width false) (addWidth { s with widthBits := tail } first)) := by
  unfold addWidth
  prep_step

private theorem width_end (s : Frame) (first : Bool) :
    step (ready (.width first) { s with widthBits := [] }) = some (ready .side { s with widthBits := [] }) := by
  prep_step

private def widthFrame (s : Frame) (w : Nat) (ones : List Bool) : Frame :=
  setBasis (setWord { s with widthBits := [] } (.bound .one) ones) .width (List.replicate w () ++ s.basis .width)

private theorem width_rest (s : Frame) (bits : List Bool) :
    RunsIn (ready (.width false) { s with widthBits := bits })
      (ready .side (widthFrame s bits.length (List.replicate bits.length false ++ s.words (.bound .one)))) (bits.length+1) := by
  induction bits generalizing s with
  | nil =>
    have endShape : widthFrame s 0 (s.words (.bound .one)) = { s with widthBits := [] } := by
      simp only [widthFrame, setBasis, setWord, List.replicate_zero, List.nil_append, Function.update_eq_self]
    simpa only [List.length_nil, List.replicate_zero, List.nil_append, Nat.zero_add, endShape] using one (width_end s false)
  | cons b bits ih =>
    have run := thenRun (one (width_cell s false b bits)) (ih (addWidth s false))
    have shape : widthFrame (addWidth s false) bits.length
        (List.replicate bits.length false ++ (addWidth s false).words (.bound .one)) =
        widthFrame s (bits.length+1) (List.replicate (bits.length+1) false ++ s.words (.bound .one)) := by
      simp only [widthFrame, addWidth, setBasis, setWord, Function.update_self, Function.update_idem,
        List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [shape] at run
    simpa only [addWidth, setBasis, setWord, List.length_cons, Nat.add_comm 1 (bits.length+1)] using run

private theorem width_first (s : Frame) (bits : List Bool) :
    RunsIn (ready (.width true) { s with widthBits := bits })
      (ready .side (widthFrame s bits.length (oneWord bits.length ++ s.words (.bound .one)))) (bits.length+1) := by
  cases bits with
  | nil =>
    have endShape : widthFrame s 0 (s.words (.bound .one)) = { s with widthBits := [] } := by
      simp only [widthFrame, setBasis, setWord, List.replicate_zero, List.nil_append, Function.update_eq_self]
    simpa only [List.length_nil, oneWord, List.nil_append, Nat.zero_add, endShape] using one (width_end s true)
  | cons b bits =>
    have run := thenRun (one (width_cell s true b bits)) (width_rest (addWidth s true) bits)
    have shape : widthFrame (addWidth s true) bits.length
        (List.replicate bits.length false ++ (addWidth s true).words (.bound .one)) =
        widthFrame s (bits.length+1) (oneWord (bits.length+1) ++ s.words (.bound .one)) := by
      simp only [widthFrame, oneWord, addWidth, setBasis, setWord, Function.update_self, Function.update_idem,
        List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [shape] at run
    simpa only [addWidth, setBasis, setWord, List.length_cons, Nat.add_comm 1 (bits.length+1)] using run

private theorem side_cell (s : Frame) (bit : Bool) (tail : List Bool) :
    step (ready .side { s with sideLittle := bit :: tail }) =
      some (ready .side (setWord { s with sideLittle := tail } (.bound .side) (bit :: s.words (.bound .side)))) := by
  prep_step

private theorem side_end (s : Frame) : step (ready .side { s with sideLittle := [] }) =
    some (ready .square { s with sideLittle := [] }) := by prep_step

private theorem side_run (s : Frame) (bits : List Bool) :
    RunsIn (ready .side { s with sideLittle := bits })
      (ready .square (setWord { s with sideLittle := [] } (.bound .side) (bits.reverse ++ s.words (.bound .side)))) (bits.length+1) := by
  induction bits generalizing s with
  | nil =>
    simpa only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add, setWord, Function.update_eq_self] using one (side_end s)
  | cons bit bits ih =>
    have r := thenRun (one (side_cell s bit bits)) (ih (setWord s (.bound .side) (bit :: s.words (.bound .side))))
    simpa only [setWord, Function.update_self, Function.update_idem, List.reverse_cons, List.singleton_append,
      List.append_assoc, List.length_cons, Nat.add_comm 1 (bits.length+1)] using r

private def horizontal : WordSource := .rule false

private theorem square_cell (s : Frame) (b : Bool) (bs : List Bool) :
    step (ready .square (setWord s horizontal (b::bs))) =
      some (ready .square (setBasis (setWord { s with savedWord := b::s.savedWord } horizontal bs)
        .square (()::s.basis .square))) := by unfold horizontal; prep_step

private theorem square_end (s : Frame) : step (ready .square (setWord s horizontal [])) =
    some (ready .restore (setWord s horizontal [])) := by unfold horizontal; prep_step

private theorem square_scan (s : Frame) (bits : List Bool) :
    RunsIn (ready .square (setWord s horizontal bits))
      (ready .restore (setBasis (setWord { s with savedWord := bits.reverse ++ s.savedWord } horizontal [])
        .square (List.replicate bits.length () ++ s.basis .square))) (bits.length+1) := by
  induction bits generalizing s with
  | nil =>
    simpa only [List.length_nil, List.reverse_nil, List.replicate_zero, List.nil_append, setBasis, setWord,
      Function.update_eq_self, Nat.zero_add] using one (square_end s)
  | cons b bits ih =>
    have a := one (square_cell s b bits)
    have r := thenRun a (ih (setBasis { s with savedWord := b::s.savedWord } .square (()::s.basis .square)))
    simp only [setWord, setBasis, Function.update_self, Function.update_idem, List.reverse_cons, List.singleton_append,
      List.append_assoc, List.length_cons, Nat.add_comm 1 (bits.length+1)] at r ⊢
    rw [show List.replicate (bits.length+1) () = List.replicate bits.length () ++ [()] from List.replicate_succ',
      List.append_assoc, List.singleton_append]
    exact r

private theorem restore_cell (s : Frame) (b : Bool) (tail : List Bool) :
    step (ready .restore { s with savedWord := b::tail }) =
      some (ready .restore (setWord { s with savedWord := tail } horizontal (b::s.words horizontal))) := by
  unfold horizontal
  prep_step

private theorem restore_end (s : Frame) : step (ready .restore { s with savedWord := [] }) =
    some (ready .afterCount { s with savedWord := [] }) := by prep_step

private theorem restore_scan (s : Frame) (bits : List Bool) :
    RunsIn (ready .restore { s with savedWord := bits })
      (ready .afterCount (setWord { s with savedWord := [] } horizontal (bits.reverse ++ s.words horizontal))) (bits.length+1) := by
  induction bits generalizing s with
  | nil =>
    simpa only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add, setWord, Function.update_eq_self] using one (restore_end s)
  | cons b bits ih =>
    have r := thenRun (one (restore_cell s b bits)) (ih (setWord s horizontal (b::s.words horizontal)))
    simpa only [setWord, Function.update_self, Function.update_idem, List.reverse_cons, List.singleton_append,
      List.append_assoc, List.length_cons, Nat.add_comm 1 (bits.length+1)] using r

private theorem count_injective : Function.Injective countPhase.slot := by
  intro x y h
  cases x <;> cases y <;> simp_all [countPhase, countSlot]

private def placeCount (s : Frame) (c : StackCopyTM.Cfg Unit) : Frame :=
  setBasis (setBasis { s with savedCount := c.stk .scratch } .tiles (c.stk .source)) (.half .after) (c.stk .target)

private theorem count_image (s : Frame) (c : StackCopyTM.Cfg Unit) :
    StackPhaseLink.image countPhase (tapes s) c =
      config (some (c.l.elim .finish .copyCount)) (.inr c.var) (placeCount s c) := by
  have h := StackPhaseLink.place_agrees countPhase count_injective (tapes s) (tapes (placeCount s c)) c.stk
    (fun k => by cases k <;> simp [placeCount, setBasis, tapes, countPhase, countSlot, StackPhaseLink.encodeTape] <;> rfl)
    (fun k missing => by
      cases k with
      | basis k =>
        cases k with
        | tiles => exact False.elim (missing ⟨.source,rfl⟩)
        | half h =>
          cases h with
          | after => exact False.elim (missing ⟨.target,rfl⟩)
          | before => rfl
        | _ => rfl
      | savedCount => exact False.elim (missing ⟨.scratch,rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem after_count (s : Frame) : step (ready .afterCount s) =
    some (config (some (.copyCount .save)) (.inr none) (setBasis s .tiles (s.basis .tiles).tail)) := by prep_step

private theorem finish_count (s : Frame) : step (config (some .finish) (.inr none) s) =
    some (config none (.inl none) (setBasis s .tiles (()::s.basis .tiles))) := by prep_step

private theorem after_run (s : Frame) (tail : List Unit) (tiles : s.basis .tiles = () :: tail)
    (scratch : s.savedCount = []) :
    RunsIn (ready .afterCount s) (config none (.inl none) (setBasis s (.half .after) (tail ++ s.basis (.half .after))))
      (1+2*(tail.length+1)+1) := by
  have enter := after_count s
  rw [tiles] at enter
  have run := StackPhaseLink.embed_run countPhase count_injective (fun _ => rfl) (tapes s)
    StackCopyTM.instructions instructions (fun _ => rfl) (StackCopyTM.run_copy tail (s.basis (.half .after)))
  rw [count_image s, count_image s] at run
  let z := setBasis (setBasis s .tiles tail) (.half .after) (tail ++ s.basis (.half .after))
  change RunsIn (config (some (.copyCount .save)) (.inr none)
    (setBasis (setBasis { s with savedCount := [] } .tiles tail) (.half .after) (s.basis (.half .after))))
    (config (some .finish) (.inr none) (setBasis (setBasis { s with savedCount := [] } .tiles tail)
      (.half .after) (tail ++ s.basis (.half .after)))) _ at run
  rw [← scratch] at run
  have initial : setBasis (setBasis s .tiles tail) (.half .after) (s.basis (.half .after)) = setBasis s .tiles tail := by
    have old : (setBasis s .tiles tail).basis (.half .after) = s.basis (.half .after) := rfl
    rw [← old]
    simp only [setBasis, Function.update_eq_self]
  rw [initial] at run
  have eq : setBasis z .tiles (()::z.basis .tiles) = setBasis s (.half .after) (tail ++ s.basis (.half .after)) := by
    unfold z
    have hs : ((setBasis (setBasis s .tiles tail) (.half .after) (tail ++ s.basis (.half .after)))).basis .tiles = tail := by
      simp only [setBasis, Function.update_of_ne (by decide : CounterTerm.tiles ≠ .half .after), Function.update_self]
    rw [hs, ← tiles]
    simp only [setBasis]
    congr 1
    rw [Function.update_comm (show CounterTerm.half .after ≠ .tiles by decide), Function.update_idem, Function.update_eq_self]
  have done := finish_count z
  rw [eq] at done
  exact thenRun (thenRun (one enter) run) (one done)

private theorem clock_bound (w d : Nat) (hd : 0 < d) :
    1+(w+1)+(w+1)+(d*d+1)+(d*d+1)+(1+2*((d-1)+1)+1) ≤ clock w d := by
  rw [show d-1+1 = d by omega]
  unfold clock
  ring_nf
  omega

/-- Turn the arithmetic output and the two raw rule tables into the word
sources and unary basis tapes consumed by the tile-template loader. -/
theorem run_prepare_fields {raw : List Bool} {f : TilingInputTM.Fields} (parsed : TilingInputTM.read raw = some f) :
    Nonempty (EvalsToInTime machine.step (start f) (some (final f))
      (clock (readNat f.side).size f.tiles)) := by
  obtain ⟨cornerOk, rulesLen, _, _⟩ := parsed_fields_bounds parsed
  let w := (readNat f.side).size
  let s₀ := inputFrame f
  let s₁ := beginFrame s₀
  let s₂ := widthFrame s₁ w (oneWord w)
  let s₃ := setWord { s₂ with sideLittle := [] } (.bound .side) s₂.sideLittle.reverse
  let bits := f.rules.take (f.tiles*f.tiles)
  let s₄ := setBasis (setWord { s₃ with savedWord := bits.reverse } horizontal []) .square (List.replicate (f.tiles*f.tiles) ())
  let s₅ := setWord { s₄ with savedWord := [] } horizontal bits
  have a := one (begin s₀)
  have b := width_first s₁ s₁.widthBits
  have widthLen : s₁.widthBits.length = w := by
    change ((TilingSideTM.final f.side).stk .width).length = _
    simp [TilingSideTM.final, TilingSideTM.config, w]
  have oldOne : s₁.words (.bound .one) = [] := rfl
  rw [widthLen, oldOne, List.append_nil] at b
  change RunsIn (ready (.width true) s₁) (ready .side s₂) _ at b
  have c := side_run s₂ s₂.sideLittle
  have sideLen : s₂.sideLittle.length = w := by
    change ((TilingSideTM.final f.side).stk .side).length = _
    simp [TilingSideTM.final, TilingSideTM.config, w]
  have oldSide : s₂.words (.bound .side) = [] := rfl
  rw [sideLen, oldSide, List.append_nil] at c
  change RunsIn (ready .side s₂) (ready .square s₃) _ at c
  have bitLen : bits.length = f.tiles*f.tiles := List.length_take_of_le (by omega)
  have keepBits : s₃.words horizontal = bits := rfl
  have oldWord : s₃.savedWord = [] := rfl
  have oldSquare : s₃.basis .square = [] := rfl
  have sq := square_scan s₃ bits
  rw [oldWord, oldSquare, List.append_nil, List.append_nil, bitLen, ← keepBits, show setWord s₃ horizontal (s₃.words horizontal) = s₃ by
    simp only [setWord, Function.update_eq_self], keepBits] at sq
  change RunsIn (ready .square s₃) (ready .restore s₄) _ at sq
  have restore := restore_scan s₄ bits.reverse
  have cleared : s₄.words horizontal = [] := by simp only [s₄, setBasis, setWord, Function.update_self]
  rw [cleared, List.reverse_reverse, List.append_nil, List.length_reverse, bitLen] at restore
  change RunsIn (ready .restore s₄) (ready .afterCount s₅) _ at restore
  let tail := List.replicate (f.tiles-1) ()
  have ht : s₅.basis .tiles = () :: tail := by
    change List.replicate f.tiles () = _
    conv_lhs => rw [show f.tiles = f.tiles-1+1 by omega, List.replicate_succ]
  have e := after_run s₅ tail ht rfl
  have oldAfter : s₅.basis (.half .after) = [] := rfl
  rw [oldAfter, List.append_nil] at e
  have hCorner : s₁.cornerFlag = [f.corner == 0] := by
    change [(List.replicate f.corner ()).head?.isNone] = _
    cases f.corner <;> rfl
  have finalShape : config none (.inl none) (setBasis s₅ (.half .after) tail) = final f := by
    unfold final config
    congr 1
    funext k
    cases k with
    | word k =>
      cases k with
      | bound k => cases k <;> rfl
      | rule dir => cases dir <;> rfl
    | basis k =>
      cases k with
      | half h => cases h <;> rfl
      | width => change List.replicate w () ++ [] = List.replicate w (); rw [List.append_nil]
      | _ => rfl
    | cornerFlag => exact hCorner
    | _ => rfl
  rw [finalShape] at e
  have all := thenRun (thenRun (thenRun (thenRun (thenRun a b) c) sq) restore) e
  apply widen all
  simpa only [tail, List.length_replicate] using clock_bound w f.tiles (Nat.zero_lt_of_lt cornerOk)

end NPOracle.GridTiling.TilingFieldPreparationTM
