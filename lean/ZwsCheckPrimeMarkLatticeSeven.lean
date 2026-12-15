import ZwsCheckPrimeMarkLatticePrice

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

local notation "τ" => Rougher.tau

lemma seven_large {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : T ≤ max x y) : T*(x^3*y^3) ≤ x^7 + y^7 := by
  rcases le_total x y with h1|h1
  · rw [max_eq_right h1] at h
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h1 3)
      (pow_nonneg hy 3)
    exact (mul_le_mul h hm (by positivity) hy).trans_eq (by ring)
  rw [max_eq_left h1] at h
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h1 3) (pow_nonneg hx 3)
  exact (mul_le_mul h hm (by positivity) hx).trans_eq (by ring)

lemma seven_short {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ T)
    (h : max x y ≤ T) : T*(x^3*y^3) ≤ T^7 := by
  have hm := mul_le_mul (pow_le_pow_left₀ hx (max_le_iff.mp h).1 3)
    (pow_le_pow_left₀ hy (max_le_iff.mp h).2 3) (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left hm ht).trans_eq (by ring)

lemma tau_peak (hp : 0 < p) (ht : p < n) :
    (2:ℝ)^peak n p ≤ max (τ p) (τ (n-p)) := by
  rw [peak]
  rcases le_total (num p) (num (n-p)) with h|h
  · rw [max_eq_right h]
    exact (omega_tau (Nat.sub_pos_of_lt ht)).trans (le_max_right ..)
  rw [max_eq_left h]
  exact (omega_tau hp).trans (le_max_left ..)

lemma huge_scale (k : ℕ) : ∀ᶠ n : ℕ in atTop,
    log n ^ k ≤ (2:ℝ)^sweepDepth n ∧ (log n^k)^7 ≤ (tunedCut n:ℝ) := by
  filter_upwards [test_exists 1 0,dyad_grows.eventually (eventually_ge_atTop (7*k)),
    logNatTop.eventually (eventually_ge_atTop 1)] with n ht hv hl
  have hm : log n ^ (7*k) ≤ (2:ℝ)^sweepDepth n := by
    refine (pow_le_pow_left₀ (log_nn _) (dyad_low n) _).trans ?_
    rw [← pow_mul,sweepDepth,sq]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hv)
  refine ⟨(pow_le_pow_right₀ hl (by omega : k ≤ 7*k)).trans hm,?_⟩
  rw [← pow_mul,mul_comm k 7]
  exact hm.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by omega : sweepDepth n ≤ 6*sweepDepth n)).trans (by exact_mod_cast ht.2.2))

#print axioms seven_large
#print axioms seven_short
#print axioms tau_peak
#print axioms huge_scale

end ZwsAudit.PrimeMark
end
