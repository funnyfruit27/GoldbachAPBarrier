import ZwsCheckStripDecomp

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Strip
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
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
open ZwsAudit.Twins
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma curve (hX : 0 < X) (hr : 0 < r) (hd : 0 < d) :
    |(harmonic (X/r/d):ℝ) -
      ((log X - log r) + (eulerMascheroniConstant - log d))| ≤
    5 * ((r:ℝ)/X)^(1/4:ℝ) * (d:ℝ)^(1/4:ℝ) := by
  have hp : 0 < (r:ℝ)*(d:ℝ) := by positivity
  have hx : (((X/r/d:ℕ):ℝ)) ≤ (X:ℝ)/(r*d) := by
    rw [Nat.div_div_eq_div_mul,le_div_iff₀ hp]
    exact_mod_cast Nat.div_mul_le_self X (r*d)
  have hy : (X:ℝ)/(r*d) < ((X/r/d:ℕ):ℝ)+1 := by
    rw [Nat.div_div_eq_div_mul,div_lt_iff₀ hp,mul_comm (_+1)]
    exact_mod_cast Nat.lt_mul_div_succ X (Nat.mul_pos hr hd)
  have hz := harmonic_gap (by positivity) hx hy
  rw [Real.log_div (by positivity) hp.ne',Real.log_mul (by positivity) (by positivity),
    show log X - (log r + log d) + eulerMascheroniConstant =
      log X - log r + (eulerMascheroniConstant - log d) by ring,
    one_div,inv_div,mul_div_right_comm,Real.mul_rpow (by positivity) (by positivity),
    ← mul_assoc] at hz
  exact hz

theorem evaluate (hX : 0 < X) (hr : 0 < r) (hm : 1 ≤ m) (hu : Icc 1 X ⊆ (m^2).divisors) :
    |levelSum (X/r) - ((log X - log r) + constantAt m)| ≤
      5 * ((r:ℝ)/X)^(1/4:ℝ) * reserve := by
  have hv := (Icc_subset_Icc (le_refl 1) (Nat.div_le_self X r)).trans hu
  rw [level_eq hv,constantAt]
  let a := log X - log r
  have ha : log X - log r = ∑ d ∈ (m^2).divisors, signedC d * a := by
    rw [← sum_mul,square_sum hm,one_mul]
  conv_lhs => arg 1; rhs; lhs; rw [ha]
  rw [← sum_add_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (majorant (m^2)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hh := Nat.pos_of_mem_divisors hd
  rw [← mul_add,← mul_sub,abs_mul,← major_scale hh,mul_left_comm _ |signedC d|]
  exact mul_le_mul_of_nonneg_left (curve hX hr hh) (abs_nonneg _)

#print axioms evaluate

end ZwsAudit.Strip
end
