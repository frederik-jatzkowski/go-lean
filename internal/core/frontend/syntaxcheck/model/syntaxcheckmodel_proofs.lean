import «internal».«core».«frontend».«syntaxcheck».«model».«syntaxcheckmodel»

namespace GoLean.«github.com/frederik-jatzkowski/go-lean/internal/core/frontend/syntaxcheck/model».Proofs

theorem «rawLoopsRejected» : Laws.«rawLoopsRejected» := by
  intro node
  simp [CheckLoop, reject]

theorem «genericSignaturesRejected» : Laws.«genericSignaturesRejected» := by
  intro node generic
  simp [CheckSignature, generic, reject]

theorem «valueReceiverRequired» : Laws.«valueReceiverRequired» := by
  intro node result accepted receiver
  cases value : node.«field:ValueReceiver» <;>
    simp_all [CheckReceiver, reject]

theorem «unnamedResultRequired» : Laws.«unnamedResultRequired» := by
  intro node result accepted
  cases named : node.«field:NamedResult» <;>
    simp_all [CheckResult, reject]

theorem «rawRangeLoopsRejected» : Laws.«rawRangeLoopsRejected» := by
  intro node
  simp [CheckRange, reject]

end GoLean.«github.com/frederik-jatzkowski/go-lean/internal/core/frontend/syntaxcheck/model».Proofs
