import ZwsCheckPrimeMarkLawDensity

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

open SpectralChen.Wave
instance law_ne (n : ℕ) (α : ℝ) : NeZero (lawMod n α) := ⟨(law_pos n α).ne'⟩

lemma fact_expand (hn : 1 ≤ n) (ev : Even n) (hz : 2 ≤ z) :
    pairFactor n z.factorial = 2*twinHead z*truncCorr n (head z) := by
  have hh : 0 < Sieve.base (head z) := by
    rw [head,Nat.floor_natCast,← fact_fraction]
    exact fraction_pos (Nat.factorial_pos _)
  rw [pairFactor,reducibleDensity,fact_primes,fact_fraction,
    show Nat.primesLE z = head z by rw [head,Nat.floor_natCast],local_expand hn ev hz]
  field_simp

lemma sigma_compare (hn : 1 ≤ n) (ev : Even n) (hz : 4 ≤ z) :
    sigma n ≤ pairFactor n z.factorial * exp (2*log n / z) := by
  have h0 := factor_pos ev (Nat.factorial_pos z)
  have ht : 0 ≤ truncCorr n (head z) :=
    prod_nonneg fun p hp => zero_le_one.trans (corr_spec (mem_inter.mp hp).2).2.2.2
  rw [full_corr n z]
  have h1 := corrFar_control hn hz
  refine mul_le_mul ?_ h1.2 (zero_le_one.trans h1.1) h0.le
  rw [fact_expand hn ev (by omega)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (twin_finite _) (by norm_num)) ht

lemma power_logs (ha : 0 < α) (j : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * log n ^ j ≤ (powerAt n α : ℝ) := by
  filter_upwards [logs_small j (C+1) ha,logNatTop.eventually (eventually_ge_atTop 1)]
    with n hn hh
  have hu := Nat.lt_floor_add_one ((n:ℝ)^α)
  unfold powerAt
  linarith only [one_le_pow₀ hh (n:=j),hn,hu]

lemma power_ge (ha : 0 < α) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, k ≤ powerAt n α := by
  simpa using power_logs ha 0 k

lemma sigma_enough (ha : 0 < α) :
    ∀ᶠ n : ℕ in atTop, Even n → sigma n ≤ 2 * pairFactor n (lawMod n α) := by
  filter_upwards [eventually_ge_atTop 1,power_ge ha 4,power_logs ha 1 4]
    with n hn hz hh ev
  have ht : 0 < (powerAt n α:ℝ) := by exact_mod_cast (by omega : 0 < powerAt n α)
  rw [pow_one] at hh
  have h1 : exp (2*log n / powerAt n α) ≤ 2 := by
    rw [← Real.le_log_iff_exp_le (by norm_num)]
    refine le_trans ?_ (show (1:ℝ)/2 ≤ log 2 from by linarith [Real.log_two_gt_d9])
    rw [div_le_iff₀ ht]
    linarith
  rw [mul_comm]
  exact (sigma_compare hn ev hz).trans
    (mul_le_mul_of_nonneg_left h1 (factor_pos ev (law_pos n α)).le)

#print axioms fact_expand
#print axioms sigma_compare
#print axioms power_logs
#print axioms power_ge
#print axioms sigma_enough

end ZwsAudit.PrimeMark
end
