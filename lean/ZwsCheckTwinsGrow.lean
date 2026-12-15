import ZwsCheckTwinsScrub

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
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
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem cut_as_power (n i : ℕ) :
    cut n i = ⌊(n:ℝ)^(1/((2:ℝ)^i):ℝ)⌋₊ := by
  obtain ⟨ha,hb⟩ := brackets n i
  have hi : (0:ℝ) < (2:ℝ)^i := by positivity
  have he : ((n:ℝ)^(1/((2:ℝ)^i):ℝ)) ^ ((2:ℕ)^i) = n := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _),Nat.cast_pow,
      Nat.cast_ofNat,one_div,inv_mul_cancel₀ hi.ne',Real.rpow_one]
  symm
  refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_,?_⟩
  · apply le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^i ≠ 0) (by positivity)
    rw [he]
    exact_mod_cast ha
  apply lt_of_not_ge
  intro h
  have hx := pow_le_pow_left₀ (by positivity) h ((2:ℕ)^i)
  rw [he] at hx
  exact hb.not_ge (by exact_mod_cast hx)

theorem cut_large (i j : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * log n ^ j ≤ cut n i := by
  filter_upwards [logs_small j (C+1) (by positivity : 0 < (1:ℝ)/((2:ℝ)^i)),
      logNatTop.eventually (eventually_ge_atTop 1)] with n h hn
  rw [cut_as_power]
  linarith only [h,one_le_pow₀ hn (n:=j),Nat.lt_floor_add_one ((n:ℝ)^(1/((2:ℝ)^i):ℝ))]

def tariff (i : ℕ) := (1+factorFee) * (4:ℝ)^(depthAt i)

lemma tariff_pos (i : ℕ) : 0 < tariff i := by
  have := fee_nonneg
  unfold tariff
  positivity

theorem at_most (hn : 4096 ≤ n) (hl : 1 ≤ log n) (hw : Piece n a b)
    (hp : p ∈ modest n i a b) :
    |baseValue n (standard n) p| ≤ tariff i * log n ^ 2 := by
  obtain ⟨ha,_,ht,_,_,_,_,hd⟩ := check_modest hn hw hp
  have hx : num p ≤ depthAt i := (le_max_left ..).trans hd
  have hf := fee_nonneg
  refine (point_cost hn hl (by omega) ht.le).trans ?_
  rw [tariff,mul_right_comm (1+factorFee)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (sq_nonneg _)) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hx) (by positivity) (by positivity)

#print axioms cut_as_power
#print axioms cut_large
#print axioms at_most

end ZwsAudit.Twins
end
