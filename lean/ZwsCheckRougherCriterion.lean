import ZwsCheckRougherMany

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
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

def Remaining : Prop :=
  ∃ j : ℕ, 3 ≤ j ∧ ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
    limitMass n + 3 * allowance n j < formula n j (start n) (stop n)

def Surplus : Prop :=
  ∃ j : ℕ, 3 ≤ j ∧ ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
    limitMass n + allowance n j < n * centralMass n

lemma step_down (hl : 5 ≤ log n) (j : ℕ) : 5 * allowance n (j+1) ≤ allowance n j := by
  have hx : 0 < log n := by linarith
  rw [allowance,allowance,pow_succ]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)]

theorem strength (g : Global) : Remaining ↔ Surplus := by
  constructor
  · rintro ⟨j,hj,h⟩
    refine ⟨j,hj,?_⟩
    filter_upwards [h,individual g j,eventually_ge_atTop 1] with n hv ha hn ev hg
    have he := (abs_le.mp (ha ev _ _ (full n))).1
    rw [total_pair hn] at he
    linarith only [he,hv ev hg]
  rintro ⟨j,hj,h⟩
  refine ⟨j+1,by omega,?_⟩
  filter_upwards [h,individual g (j+1),eventually_ge_atTop 1,
    logNatTop.eventually (eventually_ge_atTop 5)] with n hv ha hn hl ev hg
  have he := (abs_le.mp (ha ev _ _ (full n))).2
  rw [total_pair hn] at he
  linarith only [he,hv ev hg,step_down hl j]

theorem to_power (g : Global) (h : Remaining) : Tune.Remaining := by
  obtain ⟨j,_,hs⟩ := (strength g).mp h
  refine (Tune.strength g).mpr ⟨1/8,by norm_num,?_⟩
  filter_upwards [hs,logs_small j 1 (by norm_num : (0:ℝ)<1/8),eventually_ge_atTop 1,
    logNatTop.eventually (eventually_gt_atTop 0)] with n hv hu hn hl ev hg
  rw [one_mul] at hu
  refine lt_of_le_of_lt (add_le_add le_rfl ?_) (hv ev hg)
  rw [allowance,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (n:ℝ)^(3/4+1/8:ℝ))).trans_eq ?_
  rw [← Real.rpow_add (by positivity)]
  norm_num

#print axioms strength
#print axioms to_power

end ZwsAudit.Rougher
end
