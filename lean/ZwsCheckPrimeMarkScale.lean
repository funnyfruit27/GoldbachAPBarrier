import ZwsCheckPrimeMarkCash

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma scale_far (n : ℕ) : cut n 6 ^ 16 ≤ standard n := by
  rw [std_cut]
  have he : (cut n 6 ^ 16)^(2^2) ≤ n := by
    rw [← pow_mul]
    exact (brackets n 6).1
  by_contra! h
  exact (brackets n 2).2.not_ge ((Nat.pow_le_pow_left (Nat.succ_le_of_lt h) _).trans he)

theorem scale_safe (hk : 6 ≤ k) (hz : 4 ≤ cut n k) :
    cut n 6 ≤ ceilingAt n k ∧ ceilingAt n k ≤ standard n ∧
    standard n ≤ (ceilingAt n k)^2 := by
  let X := cut n 6
  let B := cut n k
  let D := ceilingAt n k
  have hb : 4 ≤ B := hz
  have hu : B ≤ X := cut_dec n hk
  have hx : 4 ≤ X := hb.trans hu
  have ht : 2 * X^4 ≤ D := by
    refine (Nat.le_div_iff_mul_le (show 0 < B^4 by positivity)).mpr ?_
    have hs : 2 * X^4 * B^4 ≤ X * X^4 * X^4 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega : 2 ≤ X)) (Nat.pow_le_pow_left hu 4)
    rw [show X * X^4 * X^4 = X^9 by ring] at hs
    exact hs.trans ((Nat.pow_le_pow_right (by omega : 0 < X) (by decide : 9 ≤ 16)).trans
      (scale_far n))
  have h1 : X ≤ D := (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) X).trans (by omega)
  refine ⟨h1,Nat.div_le_self ..,?_⟩
  have he : standard n < (D+1)*B^4 :=
    (Nat.div_lt_iff_lt_mul (show 0 < B^4 by positivity)).mp (Nat.lt_succ_self _)
  have h2 : 2*B^4 ≤ D := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 4)).trans ht
  refine he.le.trans ((Nat.mul_le_mul_right _ (by omega : D+1 ≤ 2*D)).trans ?_)
  rw [mul_right_comm,mul_comm (2*B^4),sq]
  exact Nat.mul_le_mul_left _ h2

lemma edge_logs (hk : 6 ≤ k) (hz : 4 ≤ cut n k) :
    log (standard n) ≤ log (ceilingAt n k) + 4 * log (cut n k) + log 2 ∧
    2^k * log (cut n k) ≤ log n ∧ log n ≤ 128 * log (ceilingAt n k) := by
  have h1 := cut_dec n hk
  have h2 := (scale_safe hk hz).1
  have h3 := hz.trans (h1.trans h2)
  have hl := Real.log_pos (show (1:ℝ) < cut n 6 by exact_mod_cast (by omega : 1 < cut n 6))
  have hh : 1 ≤ n := le_trans (by decide : 1 ≤ 4) (hz.trans (cut_below n k))
  have hr := (div_le_iff₀ hl).mp (log_ratio hh (hz.trans h1))
  have ht := log_order (brackets n k).1
  change log (((cut n k)^(2^k):ℕ):ℝ) ≤ log n at ht
  rw [Nat.cast_pow,log_pow,Nat.cast_pow,Nat.cast_ofNat] at ht
  norm_num at hr
  refine ⟨?_,ht,hr.trans ?_⟩
  · have hb : standard n < (ceilingAt n k + 1)*cut n k^4 :=
      (Nat.div_lt_iff_lt_mul (show 0 < cut n k^4 by positivity)).mp (Nat.lt_succ_self _)
    have he := log_order (hb.le.trans
      (Nat.mul_le_mul_right _ (by omega : ceilingAt n k+1 ≤ 2*ceilingAt n k)))
    change log (standard n) ≤ log ((2*ceilingAt n k*cut n k^4:ℕ):ℝ) at he
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,log_mul (by positivity)
      (by positivity),log_mul (by norm_num) (by positivity),log_pow] at he
    norm_num at he
    linarith only [he]
  exact mul_le_mul_of_nonneg_left (log_order h2) (by positivity : (0:ℝ) ≤ 128)

#print axioms scale_far
#print axioms scale_safe
#print axioms edge_logs

end ZwsAudit.PrimeMark
end
