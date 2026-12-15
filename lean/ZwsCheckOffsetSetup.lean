import ZwsCheckCapPowers
import ZwsCheckPositiveDens

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Offset
set_option exponentiation.threshold 12000
open SpectralChen LixiangAnalyticNumberTheory.PrimeDistribution
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def exponent : ℝ := 1/250000
def cost : ℝ := 1/10^10
def cap (n : ℕ) := (n:ℝ)^exponent
def teeth (n : ℕ) := Sieve.head (cap n)
def depth (n : ℕ) := Sieve.level (log (cap n)) 50
def active (n : ℕ) := Cap.factorsAt n (17/100) (499/1000)

lemma exponent_pos : 0 < exponent := by norm_num [exponent]
lemma cost_pos : 0 < cost := by norm_num [cost]

lemma at_cap : Tendsto cap atTop atTop :=
  (tendsto_rpow_atTop exponent_pos).comp tendsto_natCast_atTop_atTop

lemma teeth_spec : p ∈ teeth n ↔ (p:ℝ) ≤ cap n ∧ p.Prime :=
  mem_head (by unfold cap;positivity)

lemma prime_set (n : ℕ) (p : ℕ) (h : p ∈ teeth n) : p.Prime ∧ ltSum p ≤ log (cap n) := by
  obtain ⟨hp,hp'⟩ := teeth_spec.mp h
  exact ⟨hp',log_le_log (by exact_mod_cast hp'.pos) hp⟩

lemma allowance : Sieve.budget 50 ≤ 1/10^12 := by
  have he : Real.exp 32 ≤ (3:ℝ)^32 := by
    rw [show (32:ℝ) = (↑(32:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  unfold Sieve.budget
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  norm_num at he ⊢
  linarith

lemma level_eq (hn : 0 < n) :
    depth n = (n:ℝ)^(206/250000:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [depth,Sieve.level,cap,log_rpow hn',Real.rpow_def_of_pos hn']
  congr 1
  unfold exponent
  push_cast
  ring

lemma depth_small (hn : 1 ≤ n) (hr : r ∈ active n) : depth n < r := by
  rw [level_eq hn]
  exact lt_of_le_of_lt (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
    (show (206/250000:ℝ) ≤ 17/100 by norm_num)) (Cap.in_factors.mp hr).2.1

lemma depth_product (hn : 0 < n) (hr : r ∈ active n) :
    (r:ℝ) * depth n ≤ (n:ℝ)^(124956/250000:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [level_eq hn,show (124956/250000:ℝ) = 499/1000 + 206/250000 by norm_num,
    Real.rpow_add hn']
  exact mul_le_mul_of_nonneg_right (Cap.in_factors.mp hr).2.2.1 (by positivity)

theorem fits :
    ∀ᶠ n : ℕ in atTop, ∀ {a b}, Window n a b → ∀ r ∈ active n, (r:ℝ)*depth n ≤ a := by
  filter_upwards [Cap.powers_enough (by norm_num : (0:ℝ)<1-124956/250000) 2]
    with n h a b hw r hr
  have hn : 0 < n := by have := hw.large;omega
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ (n:ℝ)^(124956/250000:ℝ) by positivity)
  rw [← Real.rpow_add (by exact_mod_cast hn : (0:ℝ)<n),sub_add_cancel,rpow_one] at hh
  linarith only [depth_product hn hr,hh,show (n:ℝ) ≤ 2*a by exact_mod_cast hw.lower]

theorem base_upper : ∀ᶠ n : ℕ in atTop, log n * base (teeth n) ≤ 250000 := by
  have hm := (mertens_third_theorem_tendsto.comp at_cap).eventually
    (gt_mem_nhds (show Real.exp (-Real.eulerMascheroniConstant) < 1 from
      Real.exp_lt_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])))
  filter_upwards [hm,eventually_gt_atTop 0] with n h hn
  change log (cap n) * base (teeth n) < 1 at h
  rw [cap,log_rpow (by exact_mod_cast hn : (0:ℝ)<n),exponent] at h
  linarith

#print axioms allowance
#print axioms level_eq
#print axioms depth_product
#print axioms fits
#print axioms base_upper

end ZwsAudit.Offset
end
