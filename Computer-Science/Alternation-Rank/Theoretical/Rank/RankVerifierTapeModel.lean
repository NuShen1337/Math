import Theoretical.Rank.RankVerifierTMModel

namespace NPOracle.RankVerifierTape

open Turing

abbrev Symbol := TM2to1.Γ' RankVerifierTM.Stack RankVerifierTM.Alphabet
abbrev Label := TM2to1.Λ' RankVerifierTM.Stack RankVerifierTM.Alphabet RankVerifierTM.Label RankVerifierTM.Register
abbrev Cfg := TM1.Cfg Symbol Label RankVerifierTM.Register

local instance : Inhabited RankVerifierTM.Label := ⟨.reversePacked .toScratch⟩
local instance : Inhabited RankVerifierTM.Register := ⟨.bit none⟩

instance : Inhabited Label := ⟨.normal (.reversePacked .toScratch)⟩

private instance stackAlphabetFinite (stack : RankVerifierTM.Stack) : Fintype (RankVerifierTM.Alphabet stack) := by
  cases stack with
  | compiler k => cases k with
    | compiler k => cases k <;> infer_instance
    | header k => cases k <;> infer_instance
    | _ => infer_instance
  | guard k => cases k <;> infer_instance
  | expand k => cases k with | header k => cases k <;> infer_instance | _ => infer_instance
  | rows k => cases k with
    | row k => cases k with | evaluator k => cases k <;> infer_instance | _ => infer_instance
    | _ => infer_instance
  | pairs k => cases k with | pair k => cases k <;> infer_instance | _ => infer_instance
  | signCheck k => cases k with
    | row k => cases k with
      | part past => cases past <;> infer_instance
      | coordinate k => cases k with
        | row k => cases k with | evaluator k => cases k <;> infer_instance | _ => infer_instance
        | _ => infer_instance
      | _ => infer_instance
    | _ => infer_instance
  | _ => infer_instance

instance : Fintype Symbol := inferInstanceAs (Fintype (TM2to1.Γ' RankVerifierTM.Stack RankVerifierTM.Alphabet))

def program : Label → TM1.Stmt Symbol Label RankVerifierTM.Register := TM2to1.tr RankVerifierTM.instructions

noncomputable def support : Finset Label := TM2to1.trSupp RankVerifierTM.instructions Finset.univ

/-- Put the packed bits on the witness track in their original order.
The first cell also carries Mathlib's bottom marker. -/
def encode (input witness : List Bool) : List Symbol := TM2to1.trInit .witness (RankVerifierTM.pack input witness).reverse

def initial (input witness : List Bool) : Cfg := TM1.init (encode input witness)

def globalInitial (input witness : List Bool) : Cfg :=
  { initial input witness with l := some (.normal (.reverseGlobalPacked .toScratch)) }

def accepted (c : Cfg) : Bool := match c.var with | .result ok => ok | _ => false

end NPOracle.RankVerifierTape
