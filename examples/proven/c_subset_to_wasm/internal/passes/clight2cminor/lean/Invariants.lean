import internal.passes.clight2cminor.lean.Bridge

namespace ClightToCminor

open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir» (Expr TargetExpr)
open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/clight2cminor»

/-- Generated prefix layout of a source function's addressable objects. -/
def layout (objects : List (Imp.Id × Nat)) : frameLayout :=
  «fold».list placeObject (objects.map fun (id, bytes) =>
    ⟨encodeId id, UInt64.ofNat bytes⟩) ⟨∅, 0⟩

def compiledExpr (l : frameLayout) (e : Clight.Expr) : Cminor.Expr :=
  decodeExpr (lowerExpr (encodeExpr e) l)

def compiledStmt (l : frameLayout) (s : Clight.Stmt) : Cminor.Stmt :=
  decodeStmt (lowerStmt (encodeStmt s) l)

def compiledFunction (f : Clight.Function) : Cminor.Function :=
  ⟨f.params, f.locals, (layout f.objects).«field:Size».toNat,
    compiledStmt (layout f.objects) f.body⟩

@[simp] theorem compiledExpr_int (l : frameLayout) (n : Core.Word) :
    compiledExpr l (.int n) = .int n := by
  unfold compiledExpr
  rw [encodeExpr, lowerExpr.eq_def]
  simp [decodeExpr]

@[simp] theorem compiledExpr_var (l : frameLayout) (id : Imp.Id) :
    compiledExpr l (.var id) = .var id := by
  unfold compiledExpr
  rw [encodeExpr, lowerExpr.eq_def]
  simp [decodeExpr]

theorem compiledExpr_addr (l : frameLayout) (id : Imp.Id) :
    compiledExpr l (.addr id) = .addr ((l.«field:Offsets».get? (encodeId id)).getD 0).toNat := by
  unfold compiledExpr
  rw [encodeExpr, lowerExpr.eq_def]
  simp [decodeExpr]

@[simp] theorem compiledExpr_offset (l : frameLayout) (base displacement : Clight.Expr) :
    compiledExpr l (.offset base displacement) =
      .offset (compiledExpr l base) (compiledExpr l displacement) := by
  unfold compiledExpr
  rw [encodeExpr, lowerExpr.eq_def]
  rfl

@[simp] theorem compiledExpr_load (l : frameLayout) (address : Clight.Expr) :
    compiledExpr l (.load address) = .load (compiledExpr l address) := by
  unfold compiledExpr
  rw [encodeExpr, lowerExpr.eq_def]
  rfl

@[simp] theorem compiledExpr_bin (l : frameLayout) (op : Imp.Binop) (lhs rhs : Clight.Expr) :
    compiledExpr l (.bin op lhs rhs) = .bin op (compiledExpr l lhs) (compiledExpr l rhs) := by
  unfold compiledExpr
  rw [encodeExpr, lowerExpr.eq_def]
  simp [decodeExpr]


private theorem foldArgument (l : frameLayout) (xs : List Expr) (acc : List TargetExpr) :
    (xs.foldl (fun s e => lowerArgument e s) (arguments.mk l acc)) =
      arguments.mk l ((xs.map (fun x => lowerExpr x l)).reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons]
    change _ = _
    rw [show lowerArgument x (arguments.mk l acc) =
      arguments.mk l (lowerExpr x l :: acc) from rfl, ih]
    simp [List.reverse_cons, List.append_assoc]

private theorem lowerArguments_eq (l : frameLayout) (xs) :
    lowerArguments xs l = xs.map (fun e => lowerExpr e l) := by
  simp [lowerArguments, «fold».list, foldArgument, prependArgument]

@[simp] theorem compiledStmt_skip (l : frameLayout) :
    compiledStmt l .skip = .skip := by
  simp [compiledStmt, encodeStmt, lowerStmt.eq_def, decodeStmt,
    GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir».CminorSkip]

@[simp] theorem compiledStmt_assign (l : frameLayout) (dst : Imp.Id) (e : Clight.Expr) :
    compiledStmt l (.assign dst e) = .assign dst (compiledExpr l e) := by
  unfold compiledStmt
  rw [encodeStmt, lowerStmt.eq_def]
  simp [decodeStmt, compiledExpr]

@[simp] theorem compiledStmt_store (l : frameLayout) (a e : Clight.Expr) :
    compiledStmt l (.store a e) = .store (compiledExpr l a) (compiledExpr l e) := by
  unfold compiledStmt
  rw [encodeStmt, lowerStmt.eq_def]
  rfl

@[simp] theorem compiledStmt_seq (l : frameLayout) (a b : Clight.Stmt) :
    compiledStmt l (.seq a b) = .seq (compiledStmt l a) (compiledStmt l b) := by
  unfold compiledStmt
  rw [encodeStmt, lowerStmt.eq_def]
  rfl

@[simp] theorem compiledStmt_if (l : frameLayout) (c : Clight.Expr) (a b : Clight.Stmt) :
    compiledStmt l (.ite c a b) =
      .ite (compiledExpr l c) (compiledStmt l a) (compiledStmt l b) := by
  unfold compiledStmt
  rw [encodeStmt, lowerStmt.eq_def]
  rfl

def loopTest (l : frameLayout) (c : Clight.Expr) (body : Clight.Stmt) : Cminor.Stmt :=
  .ite (compiledExpr l c) (compiledStmt l body) (.exit 0)

@[simp] theorem compiledStmt_while (l : frameLayout) (c : Clight.Expr) (body : Clight.Stmt) :
    compiledStmt l (.while c body) = .block (.loop (loopTest l c body)) := by
  unfold compiledStmt
  rw [encodeStmt, lowerStmt.eq_def]
  rfl

@[simp] theorem compiledStmt_break (l : frameLayout) :
    compiledStmt l .break = .exit 0 := by
  unfold compiledStmt
  rw [encodeStmt, lowerStmt.eq_def]
  rfl

@[simp] theorem compiledStmt_call (l : frameLayout) (dst fn : Imp.Id) (args : List Clight.Expr) :
    compiledStmt l (.call dst fn args) = .call dst fn (args.map (compiledExpr l)) := by
  unfold compiledStmt
  rw [encodeStmt, lowerStmt.eq_def]
  simp [decodeStmt, lowerArguments_eq, List.map_map, compiledExpr, Function.comp_def]

@[simp] theorem compiledStmt_ret (l : frameLayout) (e : Clight.Expr) :
    compiledStmt l (.ret e) = .ret (compiledExpr l e) := by
  unfold compiledStmt
  rw [encodeStmt, lowerStmt.eq_def]
  rfl

@[simp] theorem lower_program (p : Clight.Program) :
    lower p = some ⟨p.functions.map compiledFunction, p.entry⟩ := by
  simp [lower, decode, Lower, encode, «fold».list, lowerFunction, prependFunction,
    List.map_map, Function.comp_def, encodeFunc, decodeFunc,
    compiledFunction, layout, compiledStmt]

/-- Every source loop continuation expands to a target loop and its exit block. -/
def compiledKont (l : frameLayout) : List Clight.Kont → List Cminor.Kont
  | [] => []
  | .seq next :: tail => .seq (compiledStmt l next) :: compiledKont l tail
  | .loop c body :: tail => .loop (loopTest l c body) :: .block :: compiledKont l tail

theorem compiled_breakTo (l : frameLayout) (ks ks' : List Clight.Kont)
    (h : Clight.breakTo ks = some ks') :
    Cminor.exitTo (compiledKont l ks) 0 = some (compiledKont l ks') := by
  induction ks with
  | nil => simp [Clight.breakTo] at h
  | cons k ks ih =>
    cases k with
    | seq _ => simpa [compiledKont, Cminor.exitTo] using ih h
    | loop _ _ =>
      simp [Clight.breakTo] at h
      subst ks'
      rfl

end ClightToCminor
