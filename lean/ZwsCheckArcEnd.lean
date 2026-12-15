import ZwsCheckArcLimit
import ZwsCheckNext

noncomputable section
open SpectralChen Finset Filter LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Arc
open ZwsAudit.Windows
variable {N X m n p q j r A M J Y : ℕ} {t x y : ℝ}

/- This file contains no assumption about Goldbach exceptions or GRH.
The implication to the platform statement via absence of exceptions remains
separate. The assertions below do not give a positive rank for any exception. -/

#print axioms absolute_mass
#print axioms prime_cost
#print axioms moment
#print axioms log_major_model
#print axioms split_integral
#print axioms uniform_major_all
#print axioms small_coeff
#print axioms forced_minor
#print axioms all_negative
#print axioms one_cut_suffices
#print axioms endpoint
#print axioms small_central_count
#print axioms almost_everywhere

end ZwsAudit.Arc
end
