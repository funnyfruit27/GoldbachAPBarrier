import ZwsCheckPrimeMarkExtendFull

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

lemma shrink_power (hn : 1 ≤ n) (hm : (m:ℝ) ≤ (β-α)*2^k) :
    (⌊(n:ℝ)^α⌋₊:ℝ) * (cut n k:ℝ)^m ≤ (n:ℝ)^β := by
  have hv : (cut n k:ℝ) ≤ (n:ℝ)^(1/((2:ℝ)^k):ℝ) := by
    rw [cut_as_power];exact Nat.floor_le (by positivity)
  refine (mul_le_mul (Nat.floor_le (by positivity)) (pow_le_pow_left₀ (Nat.cast_nonneg _) hv m)
    (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg n),
    ← Real.rpow_add (by positivity : (0:ℝ) < n)]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
  have hh := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^k)).mpr hm
  rw [div_eq_mul_inv] at hh
  rw [one_div]
  linarith only [hh]

lemma right_square (hn : 4096 ≤ n) : (n:ℝ)^(1/2:ℝ) ≤ 4*(standard n:ℝ)^2 := by
  have ht := Nat.lt_floor_add_one (Tune.fourth n)
  rw [← standard_floor] at ht
  have hu : (1:ℝ) ≤ standard n := by exact_mod_cast (standard_upper hn).2
  rw [← Real.sqrt_eq_rpow,← fourth_sq]
  refine (pow_le_pow_left₀ (by unfold Tune.fourth;positivity)
    (by linarith : Tune.fourth n ≤ 2*(standard n:ℝ)) 2).trans_eq ?_
  ring

lemma extended_exists (ha : α < 1/4) (hb : β < 1/2) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, Extended n ⌊(n:ℝ)^α⌋₊ ⌊(n:ℝ)^β⌋₊ (cut n k) := by
  obtain ⟨k,h1,h2⟩ := ((exp_gain (sub_pos.mpr ha) (11:ℕ)).and
    (exp_gain (sub_pos.mpr hb) (5:ℕ))).exists
  refine ⟨k,?_⟩
  filter_upwards [cut_ge_nat k 4,eventually_ge_atTop 4096] with n hk hn
  have hu : 1 ≤ n := by omega
  refine ⟨by omega,?_,?_⟩
  · rw [std_cut,cut_as_power n 2]
    apply Nat.le_floor
    rw [Nat.cast_mul,Nat.cast_pow]
    convert shrink_power hu h1 using 1
    norm_num
  have hv := (shrink_power hu h2).trans (right_square hn)
  have hh : (4:ℝ) ≤ cut n k := by exact_mod_cast hk
  have hw := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ (⌊(n:ℝ)^β⌋₊:ℝ)*(cut n k:ℝ)^4)
  have ht : (⌊(n:ℝ)^β⌋₊:ℝ)*(cut n k:ℝ)^4 ≤ (standard n:ℝ)^2 := by
    linarith only [hv,hw]
  exact_mod_cast ht

theorem prime_rectangle (g : Global) (ha : α < 1/4) (hb : β < 1/2) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
      boxCost n a b ⌊(n:ℝ)^α⌋₊ ⌊(n:ℝ)^β⌋₊ ≤ ε * logUnit n A := by
  obtain ⟨k,hk⟩ := extended_exists ha hb
  filter_upwards [hk,wide_rectangle g k A he] with n hh hr ev
  exact hr ev _ _ hh

#print axioms shrink_power
#print axioms right_square
#print axioms extended_exists
#print axioms prime_rectangle

end ZwsAudit.PrimeMark
end
