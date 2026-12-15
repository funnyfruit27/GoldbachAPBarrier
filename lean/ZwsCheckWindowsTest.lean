import ZwsCheckWindowsPool

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Windows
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

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

/- The number of windows may depend on both the modulus and the requested margin. -/
def Remaining : Prop :=
  ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
    ∃ F : Tiles, lawful n F ∧ breadth n F.card ^ 6 ≤ log n ^ 3 ∧
      limitMass n + D * scale n (breadth n F.card) < total n F

def Single : Prop :=
  ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
    limitMass n + D * scale n (breadth n 1) < recoveryValue n (start n) (stop n)

def Surplus : Prop :=
  ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
    limitMass n + D * scale n (breadth n 1) < n * centralMass n

lemma monotone_scale (n : ℕ) (hj : 1 ≤ j) :
    scale n (breadth n 1) ≤ scale n (breadth n j) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (zero_le_one.trans (breadth_one _ _)) _ 6
  exact max_le_max le_rfl (max_le_max le_rfl (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) (by exact_mod_cast hj)) (by norm_num)))

lemma single_size :
    ∀ᶠ n : ℕ in atTop, breadth n 1 ^ 6 ≤ log n ^ 3 := by
  filter_upwards [logarithmic zero_lt_one,logNatTop.eventually (eventually_ge_atTop 1)]
    with n hu hl
  have h := hu 1 (by rw [Nat.cast_one,log_one,zero_pow (by decide : (6:ℕ) ≠ 0)]; positivity)
  rw [one_mul] at h
  exact h.trans (pow_le_pow_right₀ hl (by decide))

lemma single_variation (n : ℕ) :
    variation n {(start n,stop n)} =
      |exactPairs n (start n) (stop n) - recoveryValue n (start n) (stop n)| := by
  rw [variation,sum_singleton,difference]

lemma positive_limit (hn : 2 ≤ n) (hl : 1 ≤ log n) (ev : Even n) : 0 < limitMass n := by
  have := Sieve.positive_mass
  have h0 : 0 < log n := by linarith
  exact lt_of_lt_of_le (by positivity) (Quint.lower hn hl ev)

theorem of_single (h : Single) : Remaining := by
  intro D hD
  filter_upwards [single_size,h D hD] with n hu hv ev hg
  refine ⟨{(start n,stop n)},Coupled.single n,by simpa only [card_singleton] using hu,?_⟩
  rw [total,card_singleton,sum_singleton]
  exact (hv ev hg).trans_le (le_abs_self _)

theorem to_single (g : Global) (h : Surplus) : Single := by
  obtain ⟨C,hC,hh⟩ := uniform g
  intro D hD
  filter_upwards [hh,single_size,h (C+D) (by positivity),eventually_ge_atTop 1]
    with n hv hu ha hn ev hg
  have ht := hv _ (Coupled.single n) (by rwa [card_singleton])
  rw [single_variation,card_singleton,total_pair hn] at ht
  linarith only [ha ev hg,(abs_le.mp ht).2]

#print axioms monotone_scale
#print axioms single_size
#print axioms of_single
#print axioms to_single

end ZwsAudit.Windows
end
