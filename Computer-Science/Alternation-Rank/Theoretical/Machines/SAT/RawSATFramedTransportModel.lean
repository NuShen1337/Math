import Theoretical.Machines.SAT.RawSATBatchModel
import Theoretical.Machines.Core.UnaryParserTMModel
import Theoretical.Machines.SAT.SATFramePayloadTMModel

namespace NPOracle.RawSATFramedTransport

open ThresholdEncoding Turing

inductive State where
  | header (config : unaryParserTM.Cfg)
  | ready (count source reversedReplies : List Bool)
  | length (count reversedReplies : List Bool) (config : unaryParserTM.Cfg)
  | payload (count reversedReplies : List Bool) (config : SATFramePayloadTM.Cfg)
  | sending (count source reversedReplies : List Bool) (config : QueryTapeDispatch.State)
  | restore (config : SATFramePayloadTM.Cfg)
  | done (replies : List Bool)
  | invalid

/-- Dispatch an already-generated raw frame. Each unary field, payload, and
answer stack is moved by the corresponding finite TM₂ state transition.
The oracle is invoked only after its current query tape is complete. -/
def step (oracle : List Bool → Bool) : State → Option State
  | .header config => some <| match unaryParserTM.step config with
    | some next => .header next
    | none => if (show Option Bool from config.var) == some false then .ready (config.stk true) (config.stk false) [] else .invalid
  | .ready [] [] replies => some (.restore (SATFramePayloadTM.config (some .restore) [] [] replies []))
  | .ready (true :: count) source replies =>
    some (.length count replies (unaryParserConfig (some ()) none source []))
  | .ready _ _ _ => some .invalid
  | .length count replies config => some <| match unaryParserTM.step config with
    | some next => .length count replies next
    | none => if (show Option Bool from config.var) == some false then
        .payload count replies (SATFramePayloadTM.config (some .take) (config.stk false) (config.stk true) [] [])
      else .invalid
  | .payload count replies config => some <| match SATFramePayloadTM.machine.step config with
    | some next => .payload count replies next
    | none => if config.var == some true then
        .sending count (config.stk .source) replies (QueryTapeDispatch.start (config.stk .payload))
      else .invalid
  | .sending count source replies (.answered answer) => some (.ready count source (answer :: replies))
  | .sending count source replies (.copying config) =>
    (QueryTapeDispatch.step oracle (.copying config)).map (.sending count source replies)
  | .restore config => some <| match SATFramePayloadTM.machine.step config with
    | some next => .restore next
    | none => .done (config.stk .payload)
  | .done _ => none
  | .invalid => none

def start (code : List Bool) : State := .header (unaryParserConfig (some ()) none code [])

def blocks (words : List (List Bool)) : List Bool := words.flatMap fun w => unary w.length ++ w

def blockClock : List (List Bool) → Nat
  | [] => 0
  | word :: rest => 5 * word.length + 11 + blockClock rest

def clock (words : List (List Bool)) : Nat :=
  words.length + 2 + 1 + blockClock words + 1 + (words.length + 1) + 1

end NPOracle.RawSATFramedTransport
