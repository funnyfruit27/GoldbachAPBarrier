import ZwsCheckTuneCentral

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

/- A variable-exponent version of ZeroMoment to retain nearly a full power of the cutoff. -/
structure DivBound (C δ : ℝ) : Prop where
  pos : 0 < δ
  low : 3*δ ≤ 1
  cpos : 0 < C
  count : ∀ q : ℕ, 1 ≤ q → (q.divisors.card:ℝ) ≤ C * (q:ℝ)^δ

def fall (δ : ℝ) (j : ℕ) := (j:ℝ)^(-(1+δ):ℝ)

lemma fall_nn (δ : ℝ) (j : ℕ) : 0 ≤ fall δ j := by unfold fall; positivity
lemma fall_sum (h : 0 < δ) : Summable (fall δ) := by
  change Summable (fun j : ℕ => (j:ℝ)^(-(1+δ):ℝ))
  simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using
    Real.summable_nat_rpow_inv.mpr (by linarith : (1:ℝ) < 1+δ)

lemma card_price (q : ℕ) : (q:ℝ)/q.totient ≤ q.divisors.card := by
  rw [← Zero.total_coeff]
  exact (sum_le_sum (fun d (_ : d ∈ q.divisors) => coeff_le d)).trans_eq
    (by rw [sum_const,nsmul_eq_mul,mul_one])

lemma denom (hc : DivBound C δ) (hq : 1 ≤ q) :
    1 / (q.totient:ℝ)^2 ≤ C^2 / (q:ℝ)^(2-2*δ:ℝ) := by
  have ht : (0:ℝ) < q := by positivity
  have hv : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hh := pow_le_pow_left₀ (by positivity) ((card_price q).trans (hc.count q hq)) 2
  rw [div_pow,mul_pow] at hh
  rw [Real.rpow_sub ht,mul_comm (2:ℝ) δ,Real.rpow_mul ht.le,
    Real.rpow_two,Real.rpow_two]
  field_simp at hh ⊢
  linarith only [hh]

theorem pointwise (hc : DivBound C δ) (hq : 1 ≤ q) (n : ℕ) :
    (q:ℝ)^(1-3*δ:ℝ) * |singularTermBinary q n| ≤
      C^2 * (n.gcd q:ℝ) * fall δ q := by
  have hx : (0:ℝ) < q := by exact_mod_cast hq
  have hy : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hg := (Complex.abs_re_le_norm _).trans (norm_ramanujanSum_le_gcd hq (-(n:ℤ)))
  simp only [Int.natAbs_neg,Int.natAbs_natCast] at hg
  have hm : |(ArithmeticFunction.moebius q:ℝ)^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    change mob q ^ 2 ≤ 1
    nlinarith [abs_le.mp (Zero.mob_le q)]
  have hc := (div_le_div_of_nonneg_right hm (sq_nonneg _)).trans (denom hc hq)
  rw [singularTermBinary,ite_eq_right (by omega : q ≠ 0),abs_mul,abs_div,abs_of_pos (sq_pos_of_pos hy)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hc hg (abs_nonneg _) (by positivity))
    (by positivity : 0 ≤ (q:ℝ)^(1-3*δ:ℝ))).trans (le_of_eq ?_)
  have ht : (q:ℝ)^(1-3*δ:ℝ) * ((q:ℝ)^(2-2*δ:ℝ))⁻¹ = fall δ q := by
    rw [← Real.rpow_neg hx.le,← Real.rpow_add hx]
    unfold fall
    congr 1
    ring
  rw [← ht]
  ring

theorem fall_dvd (hd' : 0 < δ) (hd : 1 ≤ d) (hq : d ∣ q) :
    (d:ℝ) * fall δ q ≤ fall δ (q/d) := by
  have hx : (1:ℝ) ≤ d := by exact_mod_cast hd
  have he : fall δ q = fall δ d * fall δ (q/d) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hq]
    simp only [fall,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg _)]
  have ht : (d:ℝ) * fall δ d ≤ 1 := by
    have hg : (0:ℝ) < d := by linarith
    calc
      _ = (d:ℝ)^(1+ -(1+δ):ℝ) := by rw [Real.rpow_add hg,Real.rpow_one]; rfl
      _ ≤ (d:ℝ)^(0:ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hd'])
      _ = 1 := Real.rpow_zero _
  rw [he,← mul_assoc]
  exact mul_le_of_le_one_left (fall_nn δ _) ht

theorem point_whole (hc : DivBound C δ) (hn : 1 ≤ n) (q : ℕ) :
    (q:ℝ)^(1-3*δ:ℝ) * |singularTermBinary q n| ≤
      C^2 * fall δ (q / (n.gcd q)) := by
  by_cases hq : q = 0
  · rw [hq,singularTermBinary_zero,abs_zero,mul_zero]
    exact mul_nonneg (by positivity) (fall_nn δ _)
  refine (pointwise hc (by omega : 1 ≤ q) n).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (fall_dvd hc.pos (Nat.gcd_pos_of_pos_left q hn) (Nat.gcd_dvd_right n q)) (by positivity)

#print axioms denom
#print axioms point_whole

end ZwsAudit.Tune
end
