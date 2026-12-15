import ZwsCheckPrimeMarkExtendTarget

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

def divisorCap (n K : ℕ) : Prop := ∀ m ∈ Icc 1 n, Rougher.tau m ≤ K

lemma cap_exists (k : ℕ) : ∀ᶠ n : ℕ in atTop, divisorCap n (cut n k) := by
  have he : 0 < 1/((2:ℝ)^(k+1)) := by positivity
  obtain ⟨C,hC,h⟩ := LixiangAnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow he
  filter_upwards [cut_ge_nat (k+1) 1,cut_ge_nat (k+1) ⌈2*C⌉₊] with n hu ht m hm
  obtain ⟨hm1,hm2⟩ := mem_Icc.mp hm
  have hh : (1:ℝ) ≤ cut n (k+1) := by exact_mod_cast hu
  have hv : 2*C ≤ cut n (k+1) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ht)
  have hl : (m:ℝ)^(1/((2:ℝ)^(k+1))) ≤ 2*(cut n (k+1):ℝ) := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hm2) he.le).trans ?_
    have hg := Nat.lt_floor_add_one ((n:ℝ)^(1/((2:ℝ)^(k+1))))
    rw [cut_as_power] at hh ⊢
    linarith only [hh,hg]
  have hs : (cut n (k+1):ℝ)^2 ≤ cut n k := by
    exact_mod_cast (show cut n (k+1)^2 ≤ cut n k by rw [Twins.cut,sq]; exact Nat.sqrt_le _)
  refine (h m hm1).trans ((mul_le_mul_of_nonneg_left hl hC.le).trans ?_)
  linarith only [hs,mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (cut n (k+1)))]

lemma gcd_fraction (hm : 1 ≤ m) (hq : q ∣ m) (hB : B ≡ n [MOD q]) :
    m.gcd B * q ≤ m * q.gcd n := by
  let v := m.gcd B
  have hh : v.lcm q ≤ m := Nat.le_of_dvd hm (Nat.lcm_dvd (Nat.gcd_dvd_left _ _) hq)
  have hu := Nat.gcd_dvd_right v q
  have hd : v.gcd q ∣ B := (Nat.gcd_dvd_left v q).trans (Nat.gcd_dvd_right m B)
  have hx : v.gcd q ∣ n := Nat.modEq_zero_iff_dvd.mp
    ((hB.of_dvd hu).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  have hp := Nat.pos_of_dvd_of_pos hq hm
  have ht : v.gcd q ≤ q.gcd n := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n hp)
    (Nat.dvd_gcd hu hx)
  rw [mul_comm m,← Nat.gcd_mul_lcm]
  exact Nat.mul_le_mul ht hh

lemma fourier_cap (hn : 1 ≤ n) (hc : divisorCap n K) (hm : m ∈ Icc 1 n)
    (hd : d ∣ m) (hx : Q < d) (B : ℕ) :
    |localFourier B d| * Q ≤ envelope n * ((K:ℝ)*m.gcd B) := by
  obtain ⟨hm1,hm2⟩ := mem_Icc.mp hm
  have hv := Nat.pos_of_dvd_of_pos hd hm1
  have ht : d ∈ Icc 1 n := mem_Icc.mpr ⟨hv,(Nat.le_of_dvd hm1 hd).trans hm2⟩
  have h0 := Nat.gcd_pos_of_pos_left B hm1
  have hh : |∑ t ∈ d.divisors, mob t * Tune.hits B t| ≤ (K:ℝ)*m.gcd B := by
    refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (hc _ ht) (Nat.cast_nonneg _)))
    rw [Rougher.tau,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun t h => ?_
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Zero.mob_le t)).trans ?_
    unfold Tune.hits
    split
    · rename_i hb
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (Nat.le_of_dvd h0 (Nat.dvd_gcd
        ((Nat.dvd_of_mem_divisors h).trans hd) hb))
    · rw [abs_zero]; positivity
  rw [localFourier,abs_mul,abs_of_nonneg (Zero.coeff_nonneg d),mul_right_comm]
  exact mul_le_mul ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx.le)
    (Zero.coeff_nonneg d)).trans (phi_envelope hn ht)) hh (abs_nonneg _) (env_nn _)

#print axioms cap_exists
#print axioms gcd_fraction
#print axioms fourier_cap

end ZwsAudit.PrimeMark
end
