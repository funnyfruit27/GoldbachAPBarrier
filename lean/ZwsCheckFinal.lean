import ZwsCheckMany
import ZwsCheckOriginal
import ZwsCheckDistance
import ZwsCheckTwist

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! Check all imported names, not just a simplified real-variable model. -/

#print axioms Conjectures.Goldbach.ZwsSpectral
#print axioms SpectralChen.signed_price
#print axioms SpectralChen.sharp_count
#print axioms ZwsAudit.prime_semiprime
#print axioms ZwsAudit.true_pair
#print axioms ZwsAudit.mirror_exact
#print axioms ZwsAudit.bidirectional
#print axioms ZwsAudit.sigma_eq
#print axioms ZwsAudit.zws_transfer
#print axioms ZwsAudit.reduce
#print axioms ZwsAudit.original_of_share
#print axioms ZwsAudit.no_approximation
#print axioms ZwsAudit.mean_two
#print axioms ZwsAudit.original_of_dickman_score
#print axioms ZwsAudit.identity
#print axioms ZwsAudit.exact_test
#print axioms ZwsAudit.extract
#print axioms ZwsAudit.saturation
#print axioms ZwsAudit.many_moduli

end ZwsAudit
end
