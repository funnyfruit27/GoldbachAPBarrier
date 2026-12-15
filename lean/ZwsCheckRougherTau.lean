import ZwsCheckRougherDiv

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile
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

def tally (f : ℕ → ℝ) (m : ℕ) := ∑ d ∈ m.divisors, f d
def price (n : ℕ) (f : ℕ → ℝ) := ∑ d ∈ Icc 1 n, f d * (tau d / d)

theorem weighted_tau (hn : 1 ≤ n) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ m ∈ Icc 1 n, tally f m * tau m ≤ n * (price n f * envelope n ^ 2) := by
  have hp : 0 ≤ price n f := sum_nonneg (fun i _ =>
    mul_nonneg (hf _) (div_nonneg (tau_nn _) (by positivity)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (div_harmonic hn) hp) (by positivity))
  have hu := by_factors n (fun e j => f e * (tau e / e) * (tau j / j))
    (fun i j => by have := hf i; have := tau_nn i; have := tau_nn j;positivity)
  rw [price,sum_mul]
  have hx := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)
  simp only [mul_sum] at hx ⊢
  refine le_trans ?_ hx
  refine sum_le_sum fun m hm => ?_
  rw [tally,sum_mul]
  refine sum_le_sum fun e he => ?_
  have hd := Nat.dvd_of_mem_divisors he
  have hh : tau m ≤ tau e * tau (m/e) := by simpa only [Nat.mul_div_cancel' hd] using tau_mul e (m/e)
  have he0 : 0 < e := Nat.pos_of_mem_divisors he
  have hk : 0 < m/e := Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hm).1 hd) he0
  have ht := tau_nn e
  have ht' := tau_nn (m/e)
  have hf' := hf e
  refine (mul_le_mul_of_nonneg_left hh hf').trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp hm).2)
    (by positivity))
  have hz : (m:ℝ) = e * ((m/e:ℕ):ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hd).symm
  rw [hz]
  apply le_of_eq
  field_simp

theorem square_tau (hn : 1 ≤ n) :
    ∑ m ∈ Icc 1 n, tau m ^ 2 ≤ n * envelope n ^ 4 := by
  have h := weighted_tau hn (fun _ => 1) (by simp)
  simp only [tally,price,sum_const,nsmul_eq_mul,mul_one,one_mul] at h
  simp only [sq]
  refine h.trans ?_
  rw [show (4:ℕ)=2+2 from rfl,pow_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (div_harmonic hn) (sq_nonneg _))
    (Nat.cast_nonneg n)

#print axioms weighted_tau
#print axioms square_tau

end ZwsAudit.Rougher
end
