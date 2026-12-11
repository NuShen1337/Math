import Theoretical.Witness.RelativeMark
import Theoretical.Witness.RelativeMidpoint

namespace NPOracle.OracleDiagonal.Relative.Search

open ClockedVerifier (accepts)
open Polynomial

def regs (q k : Nat) (x a : Word) : Bank := [tag q,List.replicate k true,x,a]

def node (q k : Nat) (x a : Word) : Outer := ⟨⟨1,regs q k x a⟩,[]⟩

noncomputable def step (s : Nat) := outerStep search.code mark s

variable {s q : Nat} (large : 16*q + 16 ≤ s)
include large

theorem start (w : Word) (h : w.length = q) :
    step s ⟨⟨0,[w,[]]⟩,[]⟩ = .next (node q q [] []) := by
  have h₀ : (List.replicate q true ++ [false]).length ≤ s := by simp; omega
  have h₁ : (List.replicate q true).length ≤ s := by simp; omega
  simp [step,outerStep,search,fetch,Jump.enter,value,Arg.eval,read,h,node,regs,tag,
    List.take_of_length_le h₀,List.take_of_length_le h₁]

theorem enqueue (k : Nat) (x a : Word) (len : x.length + (k+1) = q) :
    step s ⟨⟨3,regs q (k+1) x a⟩,[]⟩ =
      .next ⟨⟨4,regs q (k+1) x a⟩,[request q (mid x k)]⟩ := by
  have fits : (request q (mid x k)).length ≤ s := by rw [request_length]; omega
  rw [request,← label x k q len] at fits ⊢
  simp [step,outerStep,search,fetch,value,Arg.eval,read,regs,List.replicate_succ,
    List.take_of_length_le fits]

theorem submit (k : Nat) (x a : Word) (len : x.length + (k+1) = q) (b : Bool) :
    (⟨(⟨1,[[.reg 0],[.tail 1],[.reg 2,.reply],[.reply]]⟩ : Jump).enter s
      (regs q (k+1) x a) [b],[]⟩ : Outer) = node q k (x++[b]) [b] := by
  have ht : (tag q).length ≤ s := by simp [tag]; omega
  have hu : (List.replicate k true).length ≤ s := by simp; omega
  have hv : (x++[b]).length ≤ s := by simp; omega
  have hb : [b].length ≤ s := by simp; omega
  simp [Jump.enter,value,Arg.eval,read,regs,List.replicate_succ,node,
    List.take_of_length_le ht,List.take_of_length_le hu,List.take_of_length_le hv,
    List.take_of_length_le hb]

theorem allowed (cut : Nat) : Allowed s [mark.query (request q cut)] := by
  refine ⟨by simp; omega,fun u hu => ?_⟩
  obtain rfl := List.mem_singleton.mp hu
  have e : mark.clock.eval (request q cut).length ≤ s := by
    rw [request_length]
    simp only [mark,eval_add,eval_mul,eval_ofNat,eval_X]
    omega
  exact ⟨e,e⟩

theorem iteration (O : Oracle) (t r k : Nat) (x a : Word) (len : x.length + (k+1) = q) :
    let b := layerThreshold q (mid x k) O
    run (step s) s O (t+3) (r+1) (node q (k+1) x a) =
      run (step s) s O t r (node q k (x++[b]) [b]) := by
  have e : step s (node q (k+1) x a) = .next ⟨⟨3,regs q (k+1) x a⟩,[]⟩ := by
    simp [step,outerStep,search,fetch,node,read,regs,List.replicate_succ]
  have p := interior x k q len
  let j : Jump := ⟨1,[[.reg 0],[.tail 1],[.reg 2,.reply],[.reply]]⟩
  have post : step s ⟨⟨4,regs q (k+1) x a⟩,[request q (mid x k)]⟩ =
      .send [mark.query (request q (mid x k))] (fun bits =>
        ⟨j.enter s (regs q (k+1) x a) bits,[]⟩) := rfl
  simp only [run,e,enqueue large k x a len,post,ite_eq_left (allowed large (mid x k)),
    List.map_cons,List.map_nil,verify O q (mid x k) p.1 p.2,j,submit large k x a len]

end NPOracle.OracleDiagonal.Relative.Search
