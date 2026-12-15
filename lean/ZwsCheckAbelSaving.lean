import ZwsCheckAbelRoom

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Abel
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open ZwsAudit.Pivot hiding Remaining
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma Room.error (r : Room z n) (hX : X ≤ n) (a : ℕ) {K : ℝ} (hK : 0 < K)
    (h : ∀ {z Q n : ℕ}, 4 ≤ z → z ≤ n → Q ≤ n →
      (∑ d ∈ words z Q, (d:ℝ)⁻¹) ≤ K * (log n / log z)) :
    |discrepancy (Crown.screen z*a) X| ≤ toll*K*log z := by
  rw [mul_assoc]
  exact (disc_bound ..).trans (mul_le_mul_of_nonneg_left
    ((h r.large r.small hX).trans (mul_le_mul_of_nonneg_left r.clip hK.le)) toll_pos.le)

theorem log_saving :
    ∃ K : ℝ, 0 < K ∧ ∀ {z n a X : ℕ}, Room z n → a ∈ Icc 1 n → X ∈ Icc 1 n →
      (log z + log X) * |sm (Crown.screen z*a) X| ≤ K * log z := by
  obtain ⟨K,hK,h⟩ := Pivot.mass_bound
  have ht := toll_pos
  refine ⟨8+4*toll+toll*K,by positivity,?_⟩
  intro z n a X r ha hx
  have hu := mul_le_mul_of_nonneg_left (sm_basic (Crown.screen z*a) X) r.pos.le
  have hh : log X * |sm (Crown.screen z*a) X| ≤ toll*K*log z+(6+4*toll)*log z := by
    rw [← abs_of_nonneg (log_nn X),← abs_mul,abel_identity]
    exact (abs_add_le ..).trans (add_le_add (r.error (mem_Icc.mp hx).2 a hK @h)
      (r.spent ha hx))
  linarith only [hh,hu]

#print axioms Room.error
#print axioms log_saving

end ZwsAudit.Abel
end
