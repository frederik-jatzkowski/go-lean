package filtermodel

// CheckedContract is the modeled signature of a caller-local contract.

func validateContractSignature(object Object, signature Type, pos string) Diagnostic {
	if signature.Receiver != 0 || signature.Variadic || signature.Generic || signature.Results.Size() != 1 {
		return Diagnostic{Code: InvalidContractSignature, Pos: pos, Detail: object.Name}
	}
	return validDiagnostic()
}
