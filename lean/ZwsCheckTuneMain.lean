import ZwsCheckTuneCriterion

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

theorem strength (g : Global) : Remaining ↔ Surplus :=
  ⟨to_surplus g,fun h => of_single (single_of_surplus g h)⟩

theorem single_iff (g : Global) : Remaining ↔ Single :=
  ⟨fun h => single_of_surplus g (to_surplus g h),of_single⟩

lemma lower_scale :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(3/4+1/8:ℝ) ≤ Windows.scale n (Windows.breadth n 1) := by
  filter_upwards [logs_small 4 1 (by norm_num : (0:ℝ)<1/8),eventually_ge_atTop 1,
    logNatTop.eventually (eventually_ge_atTop 1)] with n h hn hl
  have hp : 0 < log n := by linarith
  rw [one_mul] at h
  rw [Windows.scale,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (n:ℝ)^(3/4+1/8:ℝ) * (n:ℝ)^(1/8:ℝ) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (n:ℝ) := by rw [← Real.rpow_add (by positivity)];norm_num
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Windows.breadth_one _ _))

theorem previous (g : Global) (h : Windows.Remaining) : Remaining := by
  refine (strength g).mpr ⟨1/8,by norm_num,?_⟩
  filter_upwards [(Windows.strength g).mp h 1 zero_lt_one,lower_scale] with n hh hl ev hg
  have hx := hh ev hg
  rw [one_mul] at hx
  exact lt_of_le_of_lt (add_le_add le_rfl hl) hx

theorem escape (g : Global) (h : Remaining) :
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n → ZwsAudit.threshold n < centralMass n := by
  obtain ⟨ε,_,he⟩ := to_surplus g h
  filter_upwards [he,eventually_ge_atTop 1] with n hv hn ev hg
  have h0 : 0 ≤ (n:ℝ)^(3/4+ε:ℝ) := by positivity
  have hb := hv ev hg
  rw [limitMass] at hb
  exact lt_of_mul_lt_mul_left ((le_add_of_nonneg_right h0).trans_lt hb) (by positivity)

theorem bridge (g : Global) (h : Remaining) : Sieve.Original :=
  Sieve.goal_of_escape (escape g h)

#print axioms strength
#print axioms single_iff
#print axioms previous
#print axioms escape
#print axioms bridge

end ZwsAudit.Tune
end
