import ZwsCheckWide
import ZwsCheckNine

noncomputable section
open SpectralChen Finset Filter
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Windows
variable {N X m n p j r A M J : ℕ} {t x y : ℝ}

/- Standalone entry point. The exceptional set can be chosen before the
window endpoints, t and the positive exponent j. -/
def deficient (X : ℕ) := (block X).filter (fun n => centralMass n ≤ threshold n)

theorem small_central_count (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ((deficient X).card:ℝ) ≤ X / Real.log X ^ A := by
  filter_upwards [failure_count A] with X h
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) h
  intro n hn
  obtain ⟨v,u⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨v,fun z => u.not_gt z.2.2.2⟩

#print axioms same_series
#print axioms weighted_integral
#print axioms window_model
#print axioms full_mean
#print axioms maximal
#print axioms all_cutoffs
#print axioms unconditional
#print axioms cutoff_count
#print axioms actual_cost
#print axioms all_intervals
#print axioms hits_on_slice
#print axioms score_near
#print axioms almost_everywhere
#print axioms failure_count
#print axioms small_central_count

end ZwsAudit.Windows
end
