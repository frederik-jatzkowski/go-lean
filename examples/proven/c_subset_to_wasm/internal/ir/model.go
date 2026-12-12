// Package ir defines the Clight and Cminor abstract syntax trees.
//
//golean:generate:enum Expr { ExprInt default, ExprVar, ExprAddr, ExprOffset, ExprLoad, ExprBin }
//golean:generate:enum TargetExpr { TargetExprInt default, TargetExprVar, TargetExprAddr, TargetExprOffset, TargetExprLoad, TargetExprBin }
//golean:generate:enum Stmt { StmtSkip default, StmtAssign, StmtStore, StmtSeq, StmtIf, StmtWhile, StmtBreak, StmtCall, StmtReturn }
//golean:generate:enum TargetStmt { TargetStmtSkip default, TargetStmtAssign, TargetStmtStore, TargetStmtSeq, TargetStmtIf, TargetStmtBlock, TargetStmtLoop, TargetStmtExit, TargetStmtCall, TargetStmtReturn }
package ir

import "github.com/frederik-jatzkowski/go-lean/pkg/lean"

// ID is an opaque identifier. For the Lean specifications, encode natural
// identifiers as minimal little-endian base-256 byte strings.
type ID string

type Binop uint8

const (
	Add Binop = iota
	Sub
	Mul
	DivS
	DivU
	RemS
	RemU
	Eq
	Ne
	LtS
	LtU
	LeS
	LeU
)

type ExprInt struct{ Word uint64 }

type ExprVar struct{ Name ID }

type ExprAddr struct{ Base ID }

type ExprOffset struct{ Base, Displacement Expr }

type ExprLoad struct{ Address Expr }

type ExprBin struct {
	Op          Binop
	Left, Right Expr
}

type TargetExprInt struct{ Word uint64 }

type TargetExprVar struct{ Name ID }

type TargetExprAddr struct{ Offset uint64 }

type TargetExprOffset struct{ Base, Displacement TargetExpr }

type TargetExprLoad struct{ Address TargetExpr }

type TargetExprBin struct {
	Op          Binop
	Left, Right TargetExpr
}

type StmtSkip struct{}

type StmtAssign struct {
	Dst   ID
	Value Expr
}

type StmtStore struct{ Address, Value Expr }

type StmtSeq struct{ First, Second Stmt }

type StmtIf struct {
	Condition Expr
	Yes, No   Stmt
}

type StmtWhile struct {
	Condition Expr
	Body      Stmt
}

type StmtBreak struct{}

type StmtCall struct {
	Dst, Func ID
	Args      lean.List[Expr]
}

type StmtReturn struct{ Value Expr }

type TargetStmtSkip struct{}

type TargetStmtAssign struct {
	Dst   ID
	Value TargetExpr
}

type TargetStmtStore struct{ Address, Value TargetExpr }

type TargetStmtSeq struct{ First, Second TargetStmt }

type TargetStmtIf struct {
	Condition TargetExpr
	Yes, No   TargetStmt
}

type TargetStmtBlock struct{ Body TargetStmt }

type TargetStmtLoop struct{ Body TargetStmt }

type TargetStmtExit struct{ Depth uint64 }

type TargetStmtCall struct {
	Dst, Func ID
	Args      lean.List[TargetExpr]
}

type TargetStmtReturn struct{ Value TargetExpr }

type Object struct {
	Name  ID
	Bytes uint64
}

type Function struct {
	Params, Locals lean.List[ID]
	Objects        lean.List[Object]
	Body           Stmt
}

type Program struct {
	Functions lean.List[Function]
	Entry     ID
}

type TargetFunction struct {
	Params, Locals lean.List[ID]
	StackSize      uint64
	Body           TargetStmt
}

type TargetProgram struct {
	Functions lean.List[TargetFunction]
	Entry     ID
}

// CminorSkip constructs the empty Cminor statement.
//
//golean:export
func CminorSkip() TargetStmt { return NewTargetStmtTargetStmtSkip(TargetStmtSkip{}) }
