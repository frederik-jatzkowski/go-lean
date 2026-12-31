//go:build gosetta

// Package leanmodel defines the structured output of the Lean backend.
package leanmodel

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	"github.com/frederik-jatzkowski/gosetta/pkg/gosetta"
)

func Spec() *gosetta.IRSpec {
	f := gosetta.IR().Factory(build.Types())
	workspace, module, imp := f.Sort("Workspace"), f.Sort("Module"), f.Sort("Import")
	name, part := f.Sort("Name"), f.Sort("NamePart")
	command, term := f.Sort("Command"), f.Sort("Term")
	return f.Spec(workspace,
		f.Record(workspace, f.ListField("Modules", module)),
		f.Record(module,
			f.Field[string]("Package"), f.Field[string]("Stem"),
			f.Field[bool]("Scaffold"), f.Field[bool]("Check"),
			f.ListField("Imports", imp), f.ListField("Commands", command)),
		f.Enum(imp,
			f.Variant("ExternalImport", f.Field[string]("Module")),
			f.Variant("ModelImport", f.Field[string]("Package")),
			f.Variant("ProofImport", f.Field[string]("Package"))),
		f.Record(part, f.Field[string]("Text"), f.Field[bool]("Quoted")),
		f.Record(name, f.Field[bool]("Root"), f.ListField("Parts", part)),
		f.Enum(command,
			f.Variant("Abbrev", f.SortField("Name", name), f.SortField("Type", term), f.SortField("Value", term)),
			f.Variant("Definition", f.SortField("Name", name), f.ListField("Parameters", term), f.SortField("Type", term), f.SortField("Value", term), f.SortField("Termination", term)),
			f.Variant("Opaque", f.SortField("Name", name), f.ListField("Parameters", term), f.SortField("Type", term), f.SortField("Value", term)),
			f.Variant("Theorem", f.SortField("Name", name), f.ListField("Parameters", term), f.SortField("Type", term), f.SortField("Proof", term)),
			f.Variant("SimpTheorem", f.SortField("Name", name), f.ListField("Parameters", term), f.SortField("Type", term), f.SortField("Proof", term)),
			f.Variant("Structure", f.SortField("Name", name), f.ListField("Fields", term)),
			f.Variant("Inductive", f.SortField("Name", name), f.ListField("Constructors", term)),
			f.Variant("Mutual", f.ListField("Declarations", command)),
			f.Variant("Namespace", f.SortField("Name", name), f.ListField("Declarations", command)),
			f.Variant("DisableAutoImplicit"),
			f.Variant("AuditProof", f.SortField("Proof", name), f.SortField("Law", name)),
			f.Variant("ProjectionSize", f.SortField("Name", name), f.SortField("Projection", name),
				f.SortField("RecordType", term), f.SortField("FallbackType", term),
				f.Field[int]("Index"), f.Field[int]("Arity")),
			// MemberFold is a list fold whose step knows that its item is in the list.
			f.Variant("MemberFold", f.Field[bool]("Until")),
			// OptionSize relates the size of an option to the size of its value.
			f.Variant("OptionSize"),
			f.Variant("DeclareAudit")),
		f.Enum(term,
			f.Variant("Absent"),
			f.Variant("Reference", f.SortField("Name", name)),
			f.Variant("Bound", f.Field[uint]("ID")),
			f.Variant("Wildcard"),
			f.Variant("BoolLiteral", f.Field[bool]("Value")),
			f.Variant("SignedLiteral", f.Field[int64]("Value")),
			f.Variant("UnsignedLiteral", f.Field[uint64]("Value")),
			f.Variant("ByteString", f.Field[string]("Bytes")),
			f.Variant("Apply", f.SortField("Function", term), f.ListField("Arguments", term)),
			f.Variant("Annotation", f.SortField("Value", term), f.SortField("Type", term)),
			f.Variant("Binder", f.SortField("Name", term), f.SortField("Type", term)),
			f.Variant("ImplicitBinder", f.SortField("Name", term), f.SortField("Type", term)),
			f.Variant("Let", f.SortField("Name", term), f.SortField("Value", term), f.SortField("Body", term)),
			f.Variant("If", f.SortField("Condition", term), f.SortField("Then", term), f.SortField("Else", term)),
			f.Variant("DependentIf", f.SortField("Proof", name), f.SortField("Condition", term), f.SortField("Then", term), f.SortField("Else", term)),
			f.Variant("Match", f.SortField("Value", term), f.ListField("Arms", term)),
			f.Variant("Arm", f.SortField("Pattern", term), f.SortField("Body", term)),
			f.Variant("Arrow", f.ListField("Parameters", term), f.SortField("Result", term)),
			f.Variant("Lambda", f.ListField("Parameters", term), f.SortField("Body", term)),
			f.Variant("Projection", f.SortField("Value", term), f.SortField("Field", name)),
			f.Variant("Tuple", f.ListField("Values", term)),
			f.Variant("Subtype", f.SortField("Binder", term), f.SortField("Type", term), f.SortField("Predicate", term)),
			f.Variant("ArrayLiteral", f.ListField("Values", term)),
			f.Variant("ListLiteral", f.ListField("Values", term)),
			f.Variant("IndexOption", f.SortField("Collection", term), f.SortField("Index", term)),
			f.Variant("Infix", f.Field[string]("Operator"), f.SortField("Left", term), f.SortField("Right", term)),
			f.Variant("Prefix", f.Field[string]("Operator"), f.SortField("Value", term)),
			f.Variant("UserFragment", f.Field[string]("Source")),
			f.Variant("ProofHole"),
			f.Variant("Decide"),
		),
	)
}
