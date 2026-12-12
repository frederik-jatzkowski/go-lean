import internal.passes.clight2cminor.lean.Proofs
import internal.passes.cminor2wasm.lean.Simulation

namespace Contracts.CheckedCompiler

abbrev lowerClight := ClightToCminor.lower
abbrev lowerCminor := CminorToWasm.lower
abbrev clightRelation := ClightToCminor.relate
abbrev wasmRelation := CminorToWasm.relate

theorem clight_correct {budget : Nat} (fits : budget < 2 ^ 64) :
    Contracts.ClightToCminor budget lowerClight (clightRelation budget) :=
  ClightToCminor.correct fits

theorem wasm_correct (budget : Nat) (name : String) (fits : budget < 2 ^ 32) :
    Contracts.CminorToWasm budget name (lowerCminor budget name) (wasmRelation budget) :=
  CminorToWasm.correct budget name fits

end Contracts.CheckedCompiler
