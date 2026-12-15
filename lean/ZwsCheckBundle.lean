import ZwsCheckFinal
import ZwsCheckRemainder
import ZwsCheckPrecision

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! Full check. The Dickman character statement is a premise only in the
last two estimates. Neither many_moduli nor the implication uses it. -/
#print axioms many_moduli
#print axioms exact_test
#print axioms zws_transfer
#print axioms original_of_dickman_score
#print axioms no_approximation
#print axioms exact_parity
#print axioms parity_raw
#print axioms signed_reduction
#print axioms original_of_signed
#print axioms exact_gap
#print axioms original_of_actual_gap
#print axioms split_selector
#print axioms selector_composite
#print axioms filter_bounds
#print axioms precision_bound
#print axioms explicit_filter
#print axioms exists_filter_iff
#print axioms original_of_filtered
#print axioms exact_inner
#print axioms negligible
#print axioms remaining

end ZwsAudit
end
