import Theoretical.Foundations.EtrInput.TokenLengths
import Theoretical.Foundations.EtrInput.EquationWords
import Theoretical.Foundations.EtrInput.ReadLiterals

/-! # Reading and re-emitting a prefix expression token -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

theorem end_token (p : Bits) (t : Token) (s : Bits) :
    endSymbol (p ++ (oldWord t ++ s)) p.length = (p ++ oldWord t).length := by
  cases t with
  | variableName k =>
    have he : p.length+2 = (p ++ [false,false]).length := by simp
    simp only [endSymbol,oldWord,List.append_assoc,read_tag_pair,Bool.false_eq_true,
      ↓reduceIte]
    rw [he,← List.append_assoc,step_key,List.append_assoc]
  | rational q =>
    have he : p.length+2 = (p ++ [false,true]).length := by simp
    simp only [endSymbol,oldWord,List.append_assoc,read_tag_pair,Bool.false_eq_true,
      ↓reduceIte,one_ne_zero]
    rw [he,← List.append_assoc,step_rational,List.append_assoc]
  | addition | product =>
    simp only [endSymbol,oldWord,read_tag_pair]
    norm_num

theorem token_output (p s : Bits) (t : Token) :
    tokenImage (p ++ (oldWord t ++ s)) p.length = newWord t := by
  rw [tokenImage,end_token]
  cases t with
  | variableName k =>
    have he : p.length+2 = (p ++ [false,false]).length := by simp
    simp only [oldWord,newWord,List.append_assoc,read_tag_pair,Bool.false_eq_true,↓reduceIte]
    rw [he,← List.append_assoc,← List.append_assoc p,List.length_append
      (as := p ++ [false,false]),Nat.add_sub_cancel_left,slice_read]
  | rational q =>
    have ht : readTag (p ++ (oldWord (.rational q) ++ s)) p.length ≠ 0 := by
      simp only [oldWord,List.append_assoc,read_tag_pair]
      decide
    rw [ite_eq_right ht,List.length_append,Nat.add_sub_cancel_left,slice_read]
    rfl
  | addition | product =>
    simp only [List.length_append,Nat.add_sub_cancel_left,slice_read]
    simp only [oldWord,newWord,read_tag_pair]
    norm_num

end BoundaryDomains.EtrInput
