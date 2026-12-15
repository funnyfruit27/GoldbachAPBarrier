import ZwsCheckRepeatSupply

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Repeat
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def windowsMax (n : ℕ) := power n 160

theorem width_add (hw : Window n a b) (hr : 1 ≤ r) (u : ℕ) :
    (zone n a b u r).card * r ≤ b - a + r := by
  have ha := hw.sorted
  have hb := hw.upper
  have h0 := hw.large
  rw [zone,Nat.card_Ioc]
  by_cases ht : upperIndex n a r ≤ lower n b u r
  · rw [Nat.sub_eq_zero_of_le ht,zero_mul]
    exact Nat.zero_le _
  have h1 : upperIndex n a r * r ≤ n - a - 1 := Nat.div_mul_le_self _ _
  have h2 : n-b-1 < (lower n b u r+1) * r :=
    (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le (le_max_right _ _))
  rw [Nat.sub_mul]
  rw [Nat.add_mul,one_mul] at h2
  omega

theorem fits (hv : 1 ≤ gauge n) (hm : m ≤ windowsMax n) (hr : r ∈ slopes n) :
    m*r ≤ n := by
  have h : m ≤ long n := hm.trans (pow_le_pow_right₀ hv (by decide : 160 ≤ 512))
  have hu : 1 ≤ long n := one_le_pow₀ hv
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ h).trans ((Nat.le_div_iff_mul_le hu).mp (slope_info hr).2.1)

theorem width_short (hw : Window n a b) (hv : 1 ≤ gauge n) (hm : m ≤ windowsMax n)
    (hr : r ∈ slopes n) (h : m * (b-a) ≤ n) :
    (m:ℝ) * width n a b (long n) r ≤ 2*((n:ℝ)/r) := by
  have hr1 := (slope_info hr).1.le
  have he := Nat.mul_le_mul_left m (width_add hw hr1 (long n))
  rw [← Nat.mul_assoc,Nat.mul_add] at he
  have hs : m * (zone n a b (long n) r).card * r ≤ 2*n := by
    have := fits hv hm hr; omega
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr1
  rw [← mul_div_assoc,le_div_iff₀ hr0,width]
  exact_mod_cast hs

theorem level_short (hz : Restrict n (gauge n)) (hl : Real.log n ≤ gauge n)
    (hm : m ≤ windowsMax n) (hr : r ∈ slopes n) :
    m * Real.log n ^ 2 * level (Real.log (gauge n)) 40 ^ 2 ≤ (n:ℝ)/r := by
  obtain ⟨hr',hr'',-⟩ := slope_info hr
  have hv : 1 ≤ gauge n := by exact_mod_cast hz.large
  have ha : 1 ≤ long n := one_le_pow₀ hv
  have hd := (Nat.le_div_iff_mul_le ha).mp hr''
  have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h1 : (long n:ℝ) ≤ (n:ℝ)/r := (le_div_iff₀ hr0).mpr (by
    rw [mul_comm]; exact_mod_cast hd)
  refine le_trans ?_ h1
  have h2 : (m:ℝ) ≤ (gauge n:ℝ)^160 := by
    rw [← Nat.cast_pow]; exact Nat.cast_le.mpr hm
  rw [probe_level hv,long,power,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul h2 (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hl 2)
      (sq_nonneg _) (by positivity)) (sq_nonneg _)).trans ?_
  rw [← pow_add,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ hz.large (by decide : 160+2+166*2 ≤ 512)

#print axioms width_add
#print axioms width_short
#print axioms level_short

end ZwsAudit.Repeat
end
