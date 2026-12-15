import ZwsCheckPrimeMarkNormPSD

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

local notation "τ" => Rougher.tau
variable {ι κ : Type} {P : DivForm ι} {R : DivForm κ}

structure Modest (n : ℕ) (P : DivForm ι) : Prop where
  card : P.pool.card ≤ n
  fee : ∀ i ∈ P.pool, |P.amp i| ≤ ramFee n

lemma Modest.compare (hp : Modest n P) (hn : 1 ≤ n) (ht : dilation n ≤ n) :
    dilation n * |(n*n:ℕ)*P.avg - ∑ r ∈ Icc 1 (n*n), P.evalAt r| ≤
      ((n*n:ℕ):ℝ) * (ramFee n * ramEnv n ^ 32) := by
  have hh := P.first_estimate 1 (n*n) hp.fee
  simp only [DivForm.first_one,one_mul] at hh
  refine (mul_le_mul_of_nonneg_left hh (dilation_pos n).le).trans ?_
  rw [← mul_assoc,Nat.cast_mul,mul_assoc (n:ℝ)]
  have h0 := ram_fee_nn n
  have ha := mul_le_mul ht (Nat.cast_le.mpr hp.card) (Nat.cast_nonneg _) (by positivity)
  rw [← mul_assoc (n:ℝ)]
  exact mul_le_mul ha (le_mul_of_one_le_right h0 (one_le_pow₀ (ram_one n))) h0 (by positivity)

theorem rare_compare (hp : Modest n P) (hr : Modest n R) (hn : 1 ≤ n)
    (ht : dilation n ≤ n)
    (he : ∀ r : ℕ, 0 < r → dilation n * |P.evalAt r - R.evalAt r| ≤
      2 * ramFee n * τ r ^ 5) :
    dilation n * |P.avg - R.avg| ≤ 16 * ramEnv n ^ 41 := by
  let X := n*n
  have hx : 1 ≤ X := Nat.mul_pos hn hn
  have hc := ram_fee_nn n
  have hh : dilation n * |(∑ r ∈ Icc 1 X, P.evalAt r) - ∑ r ∈ Icc 1 X, R.evalAt r| ≤
      X * (2 * ramFee n * ramEnv n ^ 32) := by
    rw [← sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (dilation_pos n).le).trans ?_
    have hm := mul_le_mul_of_nonneg_left (divisor_moment hx 5) (by positivity : 0 ≤ 2*ramFee n)
    refine le_trans ?_ (hm.trans_eq (by
      change _ = (X:ℝ)*(2*ramFee n*envelope X ^ (2^5))
      ring))
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun r h => he r (mem_Icc.mp h).1
  have hu := hp.compare hn ht
  have hv := hr.compare hn ht
  let a := ∑ r ∈ Icc 1 X, P.evalAt r
  let b := ∑ r ∈ Icc 1 X, R.evalAt r
  have hg := (abs_sub_le (X*P.avg) a (X*R.avg)).trans
    (add_le_add le_rfl (abs_sub_le a b _))
  rw [abs_sub_comm b,← mul_sub,abs_mul,Nat.abs_cast] at hg
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < X by positivity)
  rw [show 16 * ramEnv n ^ 41 = 4 * (ramFee n * ramEnv n ^ 32) by unfold ramFee;ring]
  change dilation n * |(X:ℝ)*P.avg-a| ≤ X*(ramFee n * ramEnv n ^ 32) at hu
  change dilation n * |(X:ℝ)*R.avg-b| ≤ X*(ramFee n * ramEnv n ^ 32) at hv
  change dilation n * |a-b| ≤ X*(2*ramFee n * ramEnv n ^ 32) at hh
  linarith only [mul_le_mul_of_nonneg_left hg (dilation_pos n).le,hu,hv,hh]

#print axioms Modest.compare
#print axioms rare_compare

end ZwsAudit.PrimeMark
end
