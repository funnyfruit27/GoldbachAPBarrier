import ZwsCheckAbelRadial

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

theorem small_piece :
    ∃ C : ℝ, 0 < C ∧ ∀ {z n Q : ℕ}, Room z n → Q ≤ n →
      ∀ a ∈ words z Q, (log z + log Q) * intensity z Q a ≤
        log a * intensity z Q a + C * log z := by
  obtain ⟨C,hC,h⟩ := log_saving
  refine ⟨2*C+4,by positivity,?_⟩
  intro z n Q r hQ a ha
  obtain ⟨h1,h2⟩ := mem_Icc.mp (in_word ha)
  have ht := h r (mem_Icc.mpr ⟨h1,h2.trans hQ⟩)
    (mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le h1).mpr (by simpa using h2),
      (Nat.div_le_self Q a).trans hQ⟩)
  have hs := sm_basic (Crown.screen z*a) (Q/a)
  have hl := r.pos
  have h3 := mul_le_mul ht hs (abs_nonneg _) (by positivity)
  rw [mul_assoc,← sq,sq_abs] at h3
  have h4 := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at h4
  have h5 := mul_le_mul_of_nonneg_right (split_log (in_word ha)) (intensity_nn z Q a)
  unfold intensity at h5 ⊢
  linarith only [h3,h4,h5,r.one]

theorem energy_paid :
    ∃ C : ℝ, 0 < C ∧ ∀ {z n Q : ℕ}, Room z n → Q ≤ n →
      (log z + log Q)*energyAt z Q ≤ C*log z*∑ a ∈ words z Q, (a:ℝ)⁻¹ := by
  obtain ⟨C,hC,h⟩ := weight_piece
  obtain ⟨K,hK,k⟩ := small_piece
  refine ⟨C+K,by positivity,?_⟩
  intro z n Q r hQ
  have h1 := h r hQ
  have h2 (a : ℕ) (ha : a ∈ words z Q) :
      (log z + log Q) * ((a:ℝ)⁻¹ * intensity z Q a) ≤
        log a * ((a:ℝ)⁻¹ * intensity z Q a) + K * log z * (a:ℝ)⁻¹ := by
    rw [mul_left_comm,mul_left_comm (log a),mul_comm (K * log z),← mul_add]
    exact mul_le_mul_of_nonneg_left (k r hQ a ha) (by positivity)
  rw [energyAt,mul_sum]
  refine (sum_le_sum h2).trans ?_
  rw [sum_add_distrib,← mul_sum,add_mul,add_mul]
  exact add_le_add h1 le_rfl

#print axioms small_piece
#print axioms energy_paid

end ZwsAudit.Abel
end
