import ZwsCheckTuneMiss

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

def Remaining : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
    ∃ j : ℕ, 1 ≤ j ∧ (j:ℝ) ≤ √(n:ℝ) ∧ ∃ F : Tiles, lawful n F ∧ F.card ≤ j ∧
      limitMass n + (n:ℝ)^(3/4+ε:ℝ) * √(j:ℝ) < signalTotal n (optimum n j) F

def Single : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
    limitMass n + (n:ℝ)^(3/4+ε:ℝ) < signed n (start n) (stop n) (standard n)

def Surplus : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
    limitMass n + (n:ℝ)^(3/4+ε:ℝ) < n * centralMass n

lemma twice (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2 * (n:ℝ)^(3/4+ε/2:ℝ) ≤ (n:ℝ)^(3/4+ε:ℝ) := by
  filter_upwards [logs_small 0 2 (by positivity : 0 < ε/2),eventually_ge_atTop 1]
    with n h hn
  rw [pow_zero,mul_one] at h
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (by positivity)]
  congr 1
  ring

lemma single_of_surplus (g : Global) (h : Surplus) : Single := by
  obtain ⟨ε,he,h⟩ := h
  have he' : 0 < ε/2 := by positivity
  refine ⟨_,he',?_⟩
  filter_upwards [individual g he',h,twice he,eventually_ge_atTop 1] with n hv hh ht hn ev hg
  have hl := (abs_le.mp (hv ev _ _ (full n))).2
  rw [total_pair hn] at hl
  linarith only [hh ev hg,hl,ht]

lemma of_single (h : Single) : Remaining := by
  obtain ⟨ε,he,h⟩ := h
  refine ⟨ε,he,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n hh hn ev hg
  have hj : ((1:ℕ):ℝ) ≤ √(n:ℝ) := by
    rw [Nat.cast_one]
    exact (le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; exact hn)
  refine ⟨1,le_rfl,hj,_,Coupled.single n,by simp,?_⟩
  rw [signalTotal,sum_singleton,Nat.cast_one,sqrt_one,mul_one]
  exact (hh ev hg).trans_le (le_abs_self _)

theorem to_surplus (g : Global) (h : Remaining) : Surplus := by
  obtain ⟨ε,he,h⟩ := h
  have he' : 0 < ε/2 := by positivity
  refine ⟨_,he',?_⟩
  filter_upwards [many g he',h,twice he,eventually_ge_atTop 1] with n hv hh ht hn ev hg
  obtain ⟨j,hj,hu,F,hf,hk,hs⟩ := hh ev hg
  have h0 : 1 ≤ √(j:ℝ) :=
    (le_sqrt (by norm_num) (by positivity)).mpr (by norm_num;exact hj)
  have h1 := hv ev j hj hu F hf hk
  have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ (n:ℝ)^(3/4+ε/2:ℝ)) h0
  have h3 := mul_le_mul_of_nonneg_right ht (sqrt_nonneg (j:ℝ))
  linarith only [h1,h2,h3,hs,total_upper (optimum n j) hn hf]

#print axioms single_of_surplus
#print axioms of_single
#print axioms to_surplus

end ZwsAudit.Tune
end
