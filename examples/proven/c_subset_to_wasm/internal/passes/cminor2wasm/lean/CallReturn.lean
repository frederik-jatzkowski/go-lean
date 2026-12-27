import internal.passes.cminor2wasm.lean.LocalAgreement
import internal.passes.cminor2wasm.lean.FrameEntry

namespace CminorToWasm

open Core Imp
open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm»

def variableSet (ctx : «context») (dst : Id) : List Wasm.Instr :=
  decodeCode («variable» (ClightToCminor.encodeId dst) ctx LocalSet)

theorem variableSet_found {ctx dst index}
    (found : ctx.«field:Locals»[ClightToCminor.encodeId dst]? = some index) :
    variableSet ctx dst = [.plain (.localSet index.toNat)] := by
  simp [variableSet, «variable», found, LocalSet, «instruction», decodeCode, decodeInstruction]

theorem call_code (ctx : «context») (kinds : List Bool) (dst id : Id) (args : List Cminor.Expr)
    (fnIndex : UInt64)
    (found : ctx.«field:Functions»[ClightToCminor.encodeId id]? = some ⟨fnIndex, UInt64.ofNat args.length⟩) :
    stmtCode ctx kinds (.call dst id args) =
      args.flatMap (exprCode (withLabels ctx kinds)) ++
        .call fnIndex.toNat :: variableSet (withLabels ctx kinds) dst := by
  simp only [stmtCode, IR.encodeStmt]
  rw [«emitStmt».eq_def]
  change decodeCode («emitCall» ⟨ClightToCminor.encodeId dst, ClightToCminor.encodeId id,
    args.map IR.encodeExpr⟩ (withLabels ctx kinds)) = _
  unfold «emitCall»
  change decodeCode (if !((ctx.«field:Functions»[ClightToCminor.encodeId id]?).isSome)
    then _ else _) = _
  have nested : (withLabels ctx kinds).«field:Functions».get? (ClightToCminor.encodeId id) =
      some ⟨fnIndex, UInt64.ofNat args.length⟩ := found
  rw [found, nested]
  simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, ite_false, Option.getD_some]
  obtain ⟨code, count⟩ := emitted_arguments_shape (withLabels ctx kinds) args (.Empty ⟨⟩) 0
  simp only [count, UInt64.zero_add, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
  simp only [«seq3», «seq», decodeCode, code]
  rfl

theorem call_invoke {p : Wasm.Program} {target : Wasm.Function} {index : Nat}
    (found : p.functions[index]? = some target) (reprs stack : List Wasm.Value)
    (types : reprs.map Wasm.Value.ty = target.params) :
    ∃ entered,
      Wasm.enter target reprs = some entered ∧
      Wasm.invoke p index (reprs.reverse ++ stack) = some (entered, stack) := by
  have arity : target.params.length = reprs.length := by simpa using (congrArg List.length types).symm
  let frame : Wasm.Frame :=
    ⟨reprs ++ target.locals.map (·.int 0), [], target.body, [⟨target.result, [], [], none⟩], target.result⟩
  have entered : Wasm.enter target reprs = some frame := by simp [Wasm.enter, types, frame]
  exact ⟨frame, entered, by simp [Wasm.invoke, found, arity, entered]⟩

theorem call_runs {p : Wasm.Program} {bases : Bases} {mem : Mem}
    {src : Cminor.Activation} {ctx : «context»} {f cs st}
    (kinds : List Bool) (agreement : ExprEnv bases mem src (withLabels ctx kinds) f.locals st)
    (dst id : Id) (args : List Cminor.Expr) {values : List Value}
    (evaluated : args.mapM (Cminor.eval mem src) = some values)
    (fnIndex : UInt64)
    (resolved : ctx.«field:Functions»[ClightToCminor.encodeId id]? = some ⟨fnIndex, UInt64.ofNat args.length⟩)
    (target : Wasm.Function) (targetFound : p.functions[fnIndex.toNat]? = some target)
    (targetParams : target.params = List.replicate values.length Wasm.Ty.i64)
    (tail : List Wasm.Instr) :
    ∃ reprs entered,
      RepresentsArgs bases values reprs ∧ Wasm.enter target reprs = some entered ∧
      Runs (Wasm.Step p)
        (exprState f cs st (stmtCode ctx kinds (.call dst id args) ++ tail) []) []
        (.run entered ({ f with stack := [], code := variableSet (withLabels ctx kinds) dst ++ tail } :: cs) st) := by
  let after := variableSet (withLabels ctx kinds) dst ++ tail
  obtain ⟨reprs, represented, evaluatedArgs⟩ := argumentList_runs (p := p) agreement args evaluated
    (.call fnIndex.toNat :: after) []
  obtain ⟨entered, enteredEq, invoke⟩ := call_invoke targetFound reprs [] (represented.types.trans targetParams.symm)
  refine ⟨reprs, entered, represented, enteredEq, ?_⟩
  rw [call_code ctx kinds dst id args fnIndex resolved, List.append_assoc]
  exact append_runs evaluatedArgs (.next
    (Wasm.Step.call (f := {f with stack := reprs.reverse ++ []}) invoke) (.refl _))

theorem set_runs {p : Wasm.Program} {ctx : «context»} {dst : Id} {index : UInt64}
    (found : ctx.«field:Locals»[ClightToCminor.encodeId dst]? = some index)
    {f : Wasm.Frame} {cs : List Wasm.Frame} {st : Wasm.Store} {repr locals}
    (updated : Wasm.changeLocal f.locals index.toNat repr = some locals)
    (tail : List Wasm.Instr) :
    Wasm.Step p (exprState f cs st (variableSet ctx dst ++ tail) [repr]) []
      (.run { f with code := tail, stack := [], locals } cs st) := by
  rw [variableSet_found found]
  exact Wasm.Step.plain (f := {f with stack := [repr]}) (by simp [Wasm.prim, updated])

theorem assign_code (ctx : «context») (kinds : List Bool) (dst : Id) (e : Cminor.Expr) :
    stmtCode ctx kinds (.assign dst e) =
      exprCode (withLabels ctx kinds) e ++ variableSet (withLabels ctx kinds) dst := by
  simp only [stmtCode, IR.encodeStmt]
  rw [«emitStmt».eq_def]
  rfl

theorem return_code (ctx : «context») (kinds : List Bool) (e : Cminor.Expr) :
    stmtCode ctx kinds (.ret e) = exprCode (withLabels ctx kinds) e ++
      [.plain (.localGet ctx.«field:StackBase».toNat), .plain (.globalSet 0), .ret] := by
  simp only [stmtCode, IR.encodeStmt]
  rw [«emitStmt».eq_def]
  rfl

theorem return_runs {p : Wasm.Program} {bases : Bases} {mem : Mem}
    {src : Cminor.Activation} {ctx : «context»} {f : Wasm.Frame} {cs : List Wasm.Frame}
    (kinds : List Bool) (bytes : ByteArray) (current base : BitVec 32)
    (agreement : ExprEnv bases mem src (withLabels ctx kinds) f.locals
      ⟨[⟨.i32 current, true⟩], some bytes⟩)
    (saved : f.locals[ctx.«field:StackBase».toNat]? = some (.i32 base))
    (result : f.result = some .i64)
    (e : Cminor.Expr) {n : Word} (evaluated : Cminor.eval mem src e = some (.Vint n))
    (tail : List Wasm.Instr) :
    Runs (Wasm.Step p)
      (exprState f cs ⟨[⟨.i32 current, true⟩], some bytes⟩ (stmtCode ctx kinds (.ret e) ++ tail) []) []
      (Wasm.finish [.i64 n] cs ⟨[⟨.i32 base, true⟩], some bytes⟩) := by
  let ops : List Wasm.Plain := [.localGet ctx.«field:StackBase».toNat, .globalSet 0]
  have restored := execPlain_runs p ops (.ret :: tail) cs f.labels f.result
    (before := ([.i64 n], f.locals, ⟨[⟨.i32 current, true⟩], some bytes⟩))
    (after := ([.i64 n], f.locals, ⟨[⟨.i32 base, true⟩], some bytes⟩)) (by
      simp [ops, execPlain, Wasm.prim, saved, Wasm.changeGlobal, Wasm.Value.ty])
  obtain ⟨repr, represented, runs⟩ := expression_runs (p := p) agreement e evaluated
    (ops.map Wasm.Instr.plain ++ .ret :: tail) []
  cases represented
  rw [return_code, List.append_assoc]
  refine append_runs runs (append_runs restored ?_)
  exact .next (Wasm.Step.ret (f := { f with stack := [.i64 n] })
    (by simp [result, Wasm.resultStack, Wasm.Value.ty])) (.refl _)

end CminorToWasm
