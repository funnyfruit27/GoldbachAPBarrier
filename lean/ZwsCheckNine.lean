import ZwsCheckBundle
import ZwsCheckPass
import ZwsCheckQuant

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit.Nine
variable {N m p r q d : ℕ} {t x y : ℝ}

/-! Verification entry point for the independent local result. -/
#print axioms Conjectures.Goldbach.ZwsSpectral
#print axioms nine
#print axioms at_zero
#print axioms same_parameter
#print axioms quadratic_zero
#print axioms absolute_ceiling
#print axioms bracket
#print axioms fixed_raw
#print axioms fixed_bracket
#print axioms criterion
#print axioms original_of_three
#print axioms old_improved
#print axioms singular_second
#print axioms mean_interval
#print axioms total_box
#print axioms positive_density
#print axioms positive_proportion
#print axioms two_stable

end ZwsAudit.Nine
end
