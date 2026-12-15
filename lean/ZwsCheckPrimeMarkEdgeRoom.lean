import ZwsCheckPrimeMarkEdgeProbe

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

lemma product_window (ha : α < 1/4) :
    ∃ β : ℝ, β < 1/2 ∧ ∀ᶠ n : ℕ in atTop,
      powerAt n α * (8 * standard n) ≤ powerAt n β := by
  let δ := (1/4-α)/2
  have hd : 0 < δ := by unfold δ;linarith
  refine ⟨α+(δ+1/4),by unfold δ;linarith,?_⟩
  filter_upwards [env_small 0 (by norm_num : (0:ℝ) ≤ 8) hd,eventually_ge_atTop 1] with n hv hn
  rw [pow_zero,mul_one] at hv
  have hq : (standard n:ℝ) ≤ (n:ℝ)^(1/4:ℝ) := by
    rw [std_cut,cut_as_power,show (1:ℝ)/(2:ℝ)^2 = 1/4 by norm_num]
    exact Nat.floor_le (by positivity)
  unfold powerAt
  refine Nat.le_floor ?_
  have h0 : (0:ℝ) < n := by positivity
  rw [Real.rpow_add h0,Real.rpow_add h0,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul (Nat.floor_le (by positivity))
    (mul_le_mul hv hq (Nat.cast_nonneg _) (by positivity)) (by positivity) (by positivity)

lemma bool_bound {f : Bool → ℕ → ℝ} (hf : ∀ i, broadBound n (f i) C) :
    broadBound n (fun p => ∑ i : Bool, f i p) (2*C) := by
  intro a b hw
  simp only [Fintype.sum_bool,sum_add_distrib,two_mul]
  exact (abs_add_le ..).trans (add_le_add (hf true a b hw) (hf false a b hw))

#print axioms product_window
#print axioms bool_bound

end ZwsAudit.PrimeMark
end
