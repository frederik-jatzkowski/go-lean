package loaded

import "github.com/frederik-jatzkowski/go-lean/pkg/lean"

// CheckedContract is the modeled signature of a caller-local contract.
type CheckedContract struct {
	Params lean.Array[CheckedType]
	Result CheckedType
}

func validateContractSignature(object Object, signature Type, pos string) Diagnostic {
	if signature.Receiver != 0 || signature.Variadic || signature.Generic || signature.Results.Size() != 1 {
		return Diagnostic{Code: InvalidContractSignature, Pos: pos, Detail: object.Name}
	}
	return validDiagnostic()
}
