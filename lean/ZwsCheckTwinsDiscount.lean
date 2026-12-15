import ZwsCheckTwinsPaired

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
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def scale (n z : ℕ) := 26 * sigma n * n / log z ^ 2

lemma scale_nonneg (hn : 2 ≤ n) (ev : Even n) (z : ℕ) : 0 ≤ scale n z := by
  have hs := zero_le_one.trans (sigma_ge hn ev)
  unfold scale
  positivity

lemma absorb (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ z) (hm : 1 ≤ m)
    (hb : m*z^6 ≤ n) :
    rate n z m ≤ scale n z / m := by
  have hs := mul_le_mul_of_nonneg_right (sigma_ge hn ev) (Nat.cast_nonneg n)
  have hl := Real.log_pos (show (1:ℝ) < z by exact_mod_cast (by omega : 1 < z))
  have h1 := pow_le_pow_left₀ hl.le (Real.log_le_self (Nat.cast_nonneg z)) 2
  have hv : (m:ℝ)*z^6 ≤ n := by exact_mod_cast hb
  have hw := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (m:ℝ)*z^4)
  rw [rate,scale]
  field_simp
  linarith only [hs,hw,hv]

lemma discount (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ z) (hy : z^12 ≤ n)
    (hg : ∀ p ∈ U, both n z p) (hm : 1 ≤ m) (hb : m^2 ≤ n) :
    (((U.filter fun p => m ∣ p).card):ℝ) ≤ scale n z / m := by
  have hx : m*z^6 ≤ n := by
    refine le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le n) ?_
    rw [mul_pow,← pow_mul]
    exact (Nat.mul_le_mul hb hy).trans_eq (sq _).symm
  exact (multiple hn ev hz hm (fun _ hp => hg _ (mem_filter.mp hp).1)
    (fun _ hp => (mem_filter.mp hp).2)).trans (absorb hn ev hz hm hx)

#print axioms scale_nonneg
#print axioms absorb
#print axioms discount

end ZwsAudit.Twins
end
