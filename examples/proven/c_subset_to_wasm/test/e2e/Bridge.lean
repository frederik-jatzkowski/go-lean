import internal.passes.cminor2wasm.lean.Bridge
import test.spec_eval.Wasm

namespace CminorToWasm.E2E

private def fib : Cminor.Program :=
  let n : Cminor.Expr := .var 0
  let saved : Cminor.Expr := .load (.addr 0)
  ⟨[⟨[0], [1, 2], 8, .seq (.store (.addr 0) n)
    (.ite (.bin .leS n (.int 1)) (.ret saved)
      (.seq (.call 1 0 [.bin .sub n (.int 2)])
        (.seq (.call 2 0 [.bin .sub saved (.int 1)])
          (.ret (.bin .add (.bin .add (.var 1) (.var 2)) (.bin .sub saved n))))))⟩], 0⟩

private def run (p : Wasm.Program) (fuel : Nat) (s : Wasm.State) :
    Option (Option Wasm.Value × Wasm.Store) :=
  match s with
  | .done value store => some (value, store)
  | .trapped _ => none
  | .run .. =>
    match fuel with
    | 0 => none
    | fuel + 1 => (Wasm.SpecEval.next p s).bind fun step => run p fuel step.val

private def call (p : Wasm.Program) (state : Wasm.State) : IO Wasm.Store := do
  let some (some (.i64 result), store) := run p 100000 state
    | throw (IO.userError "lowered fib(10) did not return in the frozen Wasm evaluator")
  unless result == 55 && store.globals[0]?.map Wasm.Global.value == some (.i32 0) do
    throw (IO.userError "lowered fib(10) must return 55 and restore the Wasm stack pointer")
  return store

#eval show IO Unit from do
  let name := "recursive-fibonacci"
  let args := [Wasm.Value.i64 10]
  let some p := CminorToWasm.lower 80 name fib
    | throw (IO.userError "lowering rejected the Fibonacci program")
  let some entry := Wasm.hostInvoke p name args
    | throw (IO.userError "lowered Fibonacci program does not define the named host invocation")
  let store ← call p entry
  let some frame := (Wasm.exportedFunction p name).bind fun f => Wasm.enter f args
    | throw (IO.userError "cannot reenter the Fibonacci export")
  let _ ← call p (.run frame [] store)
  IO.println "PASS generated Fibonacci lowering returns 55 twice and restores the Wasm stack pointer"

end CminorToWasm.E2E
