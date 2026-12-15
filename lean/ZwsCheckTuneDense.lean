import ZwsCheckTunePower

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Tune
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma product_saving (hn : 1 ≤ n) (hj : (j:ℝ) ≤ (n:ℝ)^(1/2-δ:ℝ)) :
    (n:ℝ)^(3/4+δ/4:ℝ) * √(j:ℝ) ≤ (n:ℝ)^(1-δ/4:ℝ) := by
  have ht : 0 < (n:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hj) (by positivity)).trans_eq ?_
  rw [sqrt_eq_rpow,← Real.rpow_mul ht.le,← Real.rpow_add ht]
  congr 1
  ring

theorem dense (g : Global) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ j : ℕ, 1 ≤ j → (j:ℝ) ≤ (n:ℝ)^(1/2-δ:ℝ) →
      ∀ F : Tiles, lawful n F → F.card ≤ j →
        deviation n (optimum n j) F ≤ (n:ℝ)^(1-δ/4:ℝ) := by
  filter_upwards [many g (by positivity : 0 < δ/4),eventually_ge_atTop 1]
    with n hv hn ev j hj hu F hf hk
  have hy : (j:ℝ) ≤ √(n:ℝ) := by
    rw [sqrt_eq_rpow]
    exact hu.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (sub_le_self _ hd.le))
  exact (hv ev j hj hy F hf hk).trans (product_saving hn hu)

theorem relative (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Even n → (n:ℝ)^(1-δ:ℝ) ≤ ε * limitMass n := by
  have hm := Sieve.positive_mass
  filter_upwards [logs_small 2 (32/(ε*mass)) hd,eventually_ge_atTop 2,
    logNatTop.eventually (eventually_ge_atTop 1)] with n hv hn hl ev
  have hp : 0 < log n := by linarith
  have ht : (0:ℝ)<n := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Quint.lower hn hl ev) he.le)
  rw [Real.rpow_sub ht,Real.rpow_one]
  field_simp at hv ⊢
  linarith only [hv]

theorem precise (g : Global) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ j : ℕ, 1 ≤ j → (j:ℝ) ≤ (n:ℝ)^(1/2-δ:ℝ) →
      ∀ F : Tiles, lawful n F → F.card ≤ j →
        deviation n (optimum n j) F ≤ ε * limitMass n := by
  filter_upwards [dense g hd,relative he (by positivity : 0 < δ/4)] with n h hu ev j hj hk F hf hz
  exact (h ev j hj hk F hf hz).trans (hu ev)

#print axioms dense
#print axioms relative
#print axioms precise

end ZwsAudit.Tune
end
