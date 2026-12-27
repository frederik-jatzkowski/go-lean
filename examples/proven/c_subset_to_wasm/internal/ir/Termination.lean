import internal.ir.ir

/-! Make generated size-of facts available across the IR package boundary. -/
namespace GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir»

@[simp] theorem ExprOffset.base_smaller (node : ExprOffset) :
    sizeOf node.«field:Base» < 1 + sizeOf node := by
  have := ExprOffset.«field_size:Base» node
  omega

@[simp] theorem ExprOffset.displacement_smaller (node : ExprOffset) :
    sizeOf node.«field:Displacement» < 1 + sizeOf node := by
  have := ExprOffset.«field_size:Displacement» node
  omega

@[simp] theorem ExprLoad.address_smaller (node : ExprLoad) :
    sizeOf node.«field:Address» < 1 + sizeOf node := by
  have := ExprLoad.«field_size:Address» node
  omega

@[simp] theorem ExprBin.left_smaller (node : ExprBin) :
    sizeOf node.«field:Left» < 1 + sizeOf node := by
  have := ExprBin.«field_size:Left» node
  omega

@[simp] theorem ExprBin.right_smaller (node : ExprBin) :
    sizeOf node.«field:Right» < 1 + sizeOf node := by
  have := ExprBin.«field_size:Right» node
  omega

@[simp] theorem StmtSeq.first_smaller (node : StmtSeq) :
    sizeOf node.«field:First» < 1 + sizeOf node := by
  have := StmtSeq.«field_size:First» node
  omega

@[simp] theorem StmtSeq.second_smaller (node : StmtSeq) :
    sizeOf node.«field:Second» < 1 + sizeOf node := by
  have := StmtSeq.«field_size:Second» node
  omega

@[simp] theorem StmtIf.yes_smaller (node : StmtIf) :
    sizeOf node.«field:Yes» < 1 + sizeOf node := by
  have := StmtIf.«field_size:Yes» node
  omega

@[simp] theorem StmtIf.no_smaller (node : StmtIf) :
    sizeOf node.«field:No» < 1 + sizeOf node := by
  have := StmtIf.«field_size:No» node
  omega

@[simp] theorem StmtWhile.body_smaller (node : StmtWhile) :
    sizeOf node.«field:Body» < 1 + sizeOf node := by
  have := StmtWhile.«field_size:Body» node
  omega

@[simp] theorem TargetExprOffset.base_smaller (node : TargetExprOffset) :
    sizeOf node.«field:Base» < 1 + sizeOf node := by
  have := TargetExprOffset.«field_size:Base» node
  omega

@[simp] theorem TargetExprOffset.displacement_smaller (node : TargetExprOffset) :
    sizeOf node.«field:Displacement» < 1 + sizeOf node := by
  have := TargetExprOffset.«field_size:Displacement» node
  omega

@[simp] theorem TargetExprLoad.address_smaller (node : TargetExprLoad) :
    sizeOf node.«field:Address» < 1 + sizeOf node := by
  have := TargetExprLoad.«field_size:Address» node
  omega

@[simp] theorem TargetExprBin.left_smaller (node : TargetExprBin) :
    sizeOf node.«field:Left» < 1 + sizeOf node := by
  have := TargetExprBin.«field_size:Left» node
  omega

@[simp] theorem TargetExprBin.right_smaller (node : TargetExprBin) :
    sizeOf node.«field:Right» < 1 + sizeOf node := by
  have := TargetExprBin.«field_size:Right» node
  omega

@[simp] theorem TargetStmtSeq.first_smaller (node : TargetStmtSeq) :
    sizeOf node.«field:First» < 1 + sizeOf node := by
  have := TargetStmtSeq.«field_size:First» node
  omega

@[simp] theorem TargetStmtSeq.second_smaller (node : TargetStmtSeq) :
    sizeOf node.«field:Second» < 1 + sizeOf node := by
  have := TargetStmtSeq.«field_size:Second» node
  omega

@[simp] theorem TargetStmtIf.yes_smaller (node : TargetStmtIf) :
    sizeOf node.«field:Yes» < 1 + sizeOf node := by
  have := TargetStmtIf.«field_size:Yes» node
  omega

@[simp] theorem TargetStmtIf.no_smaller (node : TargetStmtIf) :
    sizeOf node.«field:No» < 1 + sizeOf node := by
  have := TargetStmtIf.«field_size:No» node
  omega

@[simp] theorem TargetStmtBlock.body_smaller (node : TargetStmtBlock) :
    sizeOf node.«field:Body» < 1 + sizeOf node := by
  have := TargetStmtBlock.«field_size:Body» node
  omega

@[simp] theorem TargetStmtLoop.body_smaller (node : TargetStmtLoop) :
    sizeOf node.«field:Body» < 1 + sizeOf node := by
  have := TargetStmtLoop.«field_size:Body» node
  omega

end GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir»
