import ZwsCheckRougherBoth

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum
open scoped Topology
open ZwsAudit.Hinge hiding band rest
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def tiny (z : ℕ) (U : Finset ℕ) : Prop := U ⊆ Cap.primesTo z

lemma tiny.primes (hs : tiny z U) (p : ℕ) (hp : p ∈ U) : p.Prime :=
  (mem_filter.mp (hs hp)).2

lemma tiny.bound (hs : tiny z U) (p : ℕ) (hp : p ∈ U) : p ≤ z :=
  (mem_Icc.mp (mem_filter.mp (hs hp)).1).2

lemma tiny.fits (hs : tiny z U) (hz : z ≤ n) : U ⊆ Cap.primesTo n := by
  intro p hp
  have hh := hs.primes p hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hh.two_le,(hs.bound p hp).trans hz⟩,hh⟩

lemma exp_step (v : ℝ) : exp v ≤ 1 + v * exp v := by
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-v)) (exp_pos v).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hh
  linarith

lemma exponent_prime (hp : p.Prime) (hu : p ≤ z) (ha : 0 ≤ α) :
    (p:ℝ)^α * (2/p) ≤
     2 * (p:ℝ)⁻¹ + 2 * α * exp (log z * α) * (log p / p) := by
  have h := hp.pos
  rw [Real.rpow_def_of_pos (by positivity)]
  have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (log_order hu) ha)
  have hv := (exp_step (log p * α)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    he (mul_nonneg (log_nn p) ha)))
  exact (mul_le_mul_of_nonneg_right hv (by positivity : (0:ℝ) ≤ 2/p)).trans_eq (by ring)

lemma exponent_total (hs : tiny z U) (hz : 1 ≤ z) (hu : z ≤ n) (ha : 0 ≤ α)
    (hl : 1 < log n) (hc : 2 * (log z * α) ≤ log (log (log n))) :
    ∑ p ∈ U, (p:ℝ)^α * (2/p) ≤ 2 * Rise.reciprocal n + 4 * log (log n) := by
  have h1 : ∑ p ∈ U, (p:ℝ)⁻¹ ≤ Rise.reciprocal n :=
    sum_le_sum_of_subset_of_nonneg (hs.fits hu) (fun _ _ _ => by positivity)
  have h2 := Sieve.harmonic_primes hz (fun p hp => ⟨hs.primes p hp,hs.bound p hp⟩)
  have h3 : log z * α * exp (log z * α) ≤ log (log n) := by
    have hh := exp_le_exp.mpr hc
    rw [exp_log (log_pos hl),two_mul,exp_add] at hh
    exact le_trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) (exp_pos _).le) hh
  refine (sum_le_sum fun p hp => exponent_prime (hs.primes p hp) (hs.bound p hp) ha).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) ?_
  refine (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*α*exp (log z * α))).trans ?_
  linarith only [h3]

#print axioms exponent_prime
#print axioms exponent_total

end ZwsAudit.Rougher
end
