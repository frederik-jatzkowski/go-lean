import internal.passes.clight2cminor.lean.Spec

/-! Executable source and intermediate machines. Each computed step carries
a witness from the corresponding relational definition. -/
namespace Imp.SpecEval

open Core

inductive Outcome where
  | returned (n : Word)
  | invalidEntry | stuck | exhausted
  deriving DecidableEq, Repr

def run (done : S → Option Word) (next : S → Option S) (fuel : Nat) (s : S) : Outcome :=
  match done s with
  | some n => .returned n
  | none =>
    match fuel with
    | 0 => .exhausted
    | n + 1 =>
      match next s with
      | none => .stuck
      | some t => run done next n t

end Imp.SpecEval

namespace Clight.SpecEval

open Core Imp

def resume (p : Program) (f : Activation) (cs : List Caller) (m : Mem) (kont : List Kont) :
    Option { t // Step p (.run { f with code := .skip, kont } cs m) [] t } :=
  match kont with
  | [] => none
  | .seq next :: tail =>
    let base := { f with kont := tail }
    some ⟨.run { base with code := next } cs m, Step.next (f := base)⟩
  | .loop c body :: tail =>
    let base := { f with kont := tail }
    some ⟨.run { base with code := .while c body } cs m, Step.repeat (f := base)⟩

def stepRun (p : Program) (f : Activation) (cs : List Caller) (m : Mem) (code : Stmt) :
    Option { t // Step p (.run { f with code } cs m) [] t } :=
  match code with
  | .skip => resume p f cs m f.kont
  | .assign dst e =>
    match he : Clight.eval m f e with
    | none => none
    | some v =>
      match hs : Imp.set f.env dst v with
      | none => none
      | some env =>
        some ⟨.run { f with env, code := .skip } cs m, Step.assign (f := f) he hs⟩
  | .store a e =>
    match ha : Clight.eval m f a, he : Clight.eval m f e with
    | some addr, some v =>
      match hm : storeWord m addr v with
      | none => none
      | some m' => some ⟨.run { f with code := .skip } cs m', Step.store (f := f) ha he hm⟩
    | _, _ => none
  | .seq first next =>
    some ⟨.run { f with code := first, kont := .seq next :: f.kont } cs m, Step.seq (f := f)⟩
  | .ite c yes no =>
    match h : evalCondition (Clight.eval m f c) with
    | none => none
    | some true => some ⟨.run { f with code := yes } cs m, Step.ifTrue (f := f) h⟩
    | some false => some ⟨.run { f with code := no } cs m, Step.ifFalse (f := f) h⟩
  | .while c body =>
    match h : evalCondition (Clight.eval m f c) with
    | none => none
    | some true =>
      some ⟨.run { f with code := body, kont := .loop c body :: f.kont } cs m,
        Step.whileTrue (f := f) h⟩
    | some false => some ⟨.run { f with code := .skip } cs m, Step.whileFalse (f := f) h⟩
  | .break =>
    match h : breakTo f.kont with
    | none => none
    | some k => some ⟨.run { f with code := .skip, kont := k } cs m, Step.break (f := f) h⟩
  | .call dst fn args =>
    match hf : p.functions[fn]?, ha : args.mapM (Clight.eval m f) with
    | some callee, some values =>
      match hm : enter callee values m with
      | none => none
      | some (frame, m') =>
        some ⟨.run frame (⟨dst, { f with code := .skip }⟩ :: cs) m', Step.call (f := f) hf ha hm⟩
    | _, _ => none
  | .ret e =>
    match he : Clight.eval m f e with
    | some (.Vint n) =>
      match cs with
      | [] => some ⟨.done n m, Step.finish (f := f) he⟩
      | ⟨dst, caller⟩ :: rest =>
        match hs : Imp.set caller.env dst (.Vint n) with
        | none => none
        | some env => some ⟨.run { caller with env } rest m, Step.ret (f := f) he hs⟩
    | _ => none

def next (p : Program) (s : State) : Option { t // Step p s [] t } :=
  match s with
  | .run f cs m => stepRun p f cs m f.code
  | .done .. => none

def eval (p : Program) (args : List Word := []) (fuel : Nat := 300) : Imp.SpecEval.Outcome :=
  match initial p args with
  | none => .invalidEntry
  | some s =>
    let done : State → Option Word
      | .done n _ => some n
      | .run .. => none
    Imp.SpecEval.run done (fun s => (next p s).map Subtype.val) fuel s

#eval
  let body := Stmt.seq (.while (.int 1) (.seq .break (.ret (.int 0)))) (.ret (.int 7))
  unless eval ⟨[⟨[], [], [], body⟩], 0⟩ == Imp.SpecEval.Outcome.returned 7 do
    throw (IO.userError "break skipped the wrong continuation")

#eval
  let body := Stmt.ret (.var 0)
  unless eval ⟨[⟨[], [0], [], body⟩], 0⟩ == Imp.SpecEval.Outcome.stuck do
    throw (IO.userError "an undefined Clight local was read")

end Clight.SpecEval

namespace Cminor.SpecEval

open Core Imp

def resume (p : Program) (f : Activation) (cs : List Caller) (m : Mem) (kont : List Kont) :
    Option { t // Step p (.run { f with code := .skip, kont } cs m) [] t } :=
  match kont with
  | [] => none
  | .seq next :: tail =>
    let base := { f with kont := tail }
    some ⟨.run { base with code := next } cs m, Step.next (f := base)⟩
  | .block :: tail =>
    let base := { f with kont := tail }
    some ⟨.run { base with code := .skip } cs m, Step.endBlock (f := base)⟩
  | .loop body :: tail =>
    let base := { f with kont := tail }
    some ⟨.run { base with code := body, kont := .loop body :: tail } cs m,
      Step.repeat (f := base)⟩

def stepRun (p : Program) (f : Activation) (cs : List Caller) (m : Mem) (code : Stmt) :
    Option { t // Step p (.run { f with code } cs m) [] t } :=
  match code with
  | .skip => resume p f cs m f.kont
  | .assign dst e =>
    match he : Cminor.eval m f e with
    | none => none
    | some v =>
      match hs : Imp.set f.env dst v with
      | none => none
      | some env =>
        some ⟨.run { f with env, code := .skip } cs m, Step.assign (f := f) he hs⟩
  | .store a e =>
    match ha : Cminor.eval m f a, he : Cminor.eval m f e with
    | some addr, some v =>
      match hm : storeWord m addr v with
      | none => none
      | some m' => some ⟨.run { f with code := .skip } cs m', Step.store (f := f) ha he hm⟩
    | _, _ => none
  | .seq first next =>
    some ⟨.run { f with code := first, kont := .seq next :: f.kont } cs m, Step.seq (f := f)⟩
  | .ite c yes no =>
    match h : evalCondition (Cminor.eval m f c) with
    | none => none
    | some true => some ⟨.run { f with code := yes } cs m, Step.ifTrue (f := f) h⟩
    | some false => some ⟨.run { f with code := no } cs m, Step.ifFalse (f := f) h⟩
  | .block body =>
    some ⟨.run { f with code := body, kont := .block :: f.kont } cs m, Step.block (f := f)⟩
  | .loop body =>
    some ⟨.run { f with code := body, kont := .loop body :: f.kont } cs m, Step.loop (f := f)⟩
  | .exit depth =>
    match h : exitTo f.kont depth with
    | none => none
    | some k => some ⟨.run { f with code := .skip, kont := k } cs m, Step.exit (f := f) h⟩
  | .call dst fn args =>
    match hf : p.functions[fn]?, ha : args.mapM (Cminor.eval m f) with
    | some callee, some values =>
      match hm : enter callee values m with
      | none => none
      | some (frame, m') =>
        some ⟨.run frame (⟨dst, { f with code := .skip }⟩ :: cs) m', Step.call (f := f) hf ha hm⟩
    | _, _ => none
  | .ret e =>
    match he : Cminor.eval m f e with
    | some (.Vint n) =>
      match cs with
      | [] => some ⟨.done n m, Step.finish (f := f) he⟩
      | ⟨dst, caller⟩ :: rest =>
        match hs : Imp.set caller.env dst (.Vint n) with
        | none => none
        | some env => some ⟨.run { caller with env } rest m, Step.ret (f := f) he hs⟩
    | _ => none

def next (p : Program) (s : State) : Option { t // Step p s [] t } :=
  match s with
  | .run f cs m => stepRun p f cs m f.code
  | .done .. => none

def eval (p : Program) (args : List Word := []) (fuel : Nat := 300) : Imp.SpecEval.Outcome :=
  match initial p args with
  | none => .invalidEntry
  | some s =>
    let done : State → Option Word
      | .done n _ => some n
      | .run .. => none
    Imp.SpecEval.run done (fun s => (next p s).map Subtype.val) fuel s

#eval
  let inner := Stmt.loop (.block (.exit 1))
  let body := Stmt.seq (.block (.seq inner (.ret (.int 0)))) (.ret (.int 19))
  unless eval ⟨[⟨[], [], 0, body⟩], 0⟩ == Imp.SpecEval.Outcome.returned 19 do
    throw (IO.userError "exit counted a loop as a block")

#eval
  let body := Stmt.seq (.store (.addr 1) (.int 123)) (.ret (.load (.addr 1)))
  unless eval ⟨[⟨[], [], 9, body⟩], 0⟩ == Imp.SpecEval.Outcome.returned 123 do
    throw (IO.userError "Cminor did not retain the stored word")

#eval
  let body := Stmt.ret (.load (.addr 1))
  unless eval ⟨[⟨[], [], 8, body⟩], 0⟩ == Imp.SpecEval.Outcome.stuck do
    throw (IO.userError "a Cminor load crossed its stack block")

end Cminor.SpecEval
