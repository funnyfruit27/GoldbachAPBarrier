import ZwsCheckQuintCentral
import ZwsCheckZeroSurplus

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quint
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma k_high (n : ℕ) : 1 ≤ (ZwsAudit.k n : ℝ) := by
  unfold ZwsAudit.k
  rw [Nat.cast_max,Nat.cast_one]
  exact le_max_left _ _

def limitMass (n : ℕ) := n * ZwsAudit.threshold n

lemma lower (hn : 2 ≤ n) (hl : 1 ≤ log n) (ev : Even n) :
    (n:ℝ)*mass / (32 * log n ^ 2) ≤ limitMass n := by
  have hp : 0 < (ZwsAudit.k n:ℝ) := lt_of_lt_of_le zero_lt_one (k_high n)
  have hm := Sieve.positive_mass
  have hs := lt_of_lt_of_le zero_lt_one (Zero.sigma_ge hn ev)
  rw [limitMass,ZwsAudit.threshold,← mul_div_assoc]
  have h1 : (n:ℝ) * mass ≤ n * (mass * sigma n) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (Zero.sigma_ge hn ev)
  have h2 : 32 * (ZwsAudit.k n:ℝ) ≤ 32 * log n ^ 2 :=
    mul_le_mul_of_nonneg_left (Zero.k_upper hl) (by norm_num)
  exact div_le_div₀ (by positivity) h1 (by positivity) h2

theorem small (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → asymPrice C n ≤ ε * limitMass n := by
  have hm := Sieve.positive_mass
  filter_upwards [eventually_ge_atTop 2,logNatTop.eventually (eventually_ge_atTop 1),
    logNatTop.eventually (eventually_ge_atTop ((32*C/(ε*mass))^2))] with n hn hl h ev
  have hp : 0 < log n := by linarith
  have hs : 32*C/(ε*mass) ≤ √(log n) := (le_sqrt (by positivity) hp.le).mpr h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lower hn hl ev) he.le)
  rw [asymPrice]
  have h1 := (div_le_iff₀ (by positivity : 0 < ε * mass)).mp hs
  field_simp
  linarith only [h1]

theorem precise (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      |n * (centralMass n - ZwsAudit.threshold n) - offset n| ≤ ε * limitMass n := by
  obtain ⟨C,hC,h⟩ := estimate g
  filter_upwards [h,small hC he] with n h1 h2 ev
  exact (h1 ev).trans (h2 ev)

theorem necessary (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
      offset n ≤ ε * limitMass n := by
  filter_upwards [precise g he] with n h ev hc
  linarith only [(abs_le.mp (h ev)).1,mul_nonpos_of_nonneg_of_nonpos
    (by positivity : 0 ≤ (n:ℝ)) (sub_nonpos.mpr hc)]

#print axioms lower
#print axioms small
#print axioms precise
#print axioms necessary

end ZwsAudit.Quint
end
