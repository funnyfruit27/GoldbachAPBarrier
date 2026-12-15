import ZwsCheckPrimeMarkRamScale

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
variable {ι : Type} {P : DivForm ι}

def ramEnv (n : ℕ) := envelope (n*n)
def ramFee (n : ℕ) := 4 * ramEnv n ^ 9
def ramPrice (n : ℕ) := 8 * ramEnv n ^ 25

lemma ram_one (n : ℕ) : 1 ≤ ramEnv n := env_one _
lemma ram_fee_nn (n : ℕ) : 0 ≤ ramFee n := by have := ram_one n;unfold ramFee;positivity
lemma ram_price_nn (n : ℕ) : 0 ≤ ramPrice n := by have := ram_one n;unfold ramPrice;positivity
lemma tau_one (ht : 0 < t) : 1 ≤ τ t :=
  (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans (omega_tau ht)

structure Prepared (n : ℕ) (P : DivForm ι) : Prop where
  card : P.pool.card ≤ n
  length : P.within n
  size : ∀ i ∈ P.pool, |P.amp i| ≤ ramFee n
  point : ∀ r : ℕ, 0 < r → |P.evalAt r| ≤ ramFee n * τ r ^ 3
  sift : ∀ r : ℕ, 0 < r → num r ≤ sweepDepth n → ¬beyond (tunedCut n) r → P.evalAt r = 0

lemma Prepared.bound (hp : Prepared n P) (hn : 1 ≤ n) (ht : 0 < t)
    (h0 : 0 ≤ T) (hT : T ≤ n)
    (h : ∀ r : ℕ, 0 < r → P.evalAt (t*r) ≠ 0 → T ≤ τ (t*r)) :
    T * |P.first t| ≤ ramPrice n * τ t ^ 4 := by
  let X := n*n
  have hx : 1 ≤ X := Nat.mul_pos hn hn
  have he := ram_one n
  have hc := ram_fee_nn n
  have hf := tau_one ht
  have hh : T * (P.pool.card * ramFee n) ≤
      X * (ramFee n * τ t ^ 4 * ramEnv n ^ 16) := by
    rw [← mul_assoc]
    have h1 : T * P.pool.card ≤ X := by
      rw [show (X:ℝ) = (n:ℝ)*n by unfold X;push_cast;rfl]
      exact mul_le_mul hT (Nat.cast_le.mpr hp.card) (Nat.cast_nonneg _) (by positivity)
    exact mul_le_mul h1 ((le_mul_of_one_le_right hc (one_le_pow₀ hf)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ he))) hc (by positivity)
  have hm : T * |∑ r ∈ Icc 1 X, P.evalAt (t*r)| ≤
      X * (ramFee n * τ t ^ 4 * ramEnv n ^ 16) := by
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) h0).trans ?_
    have hg := mul_le_mul_of_nonneg_left (divisor_moment hx 4)
      (by positivity : 0 ≤ ramFee n * τ t ^ 4)
    refine le_trans ?_ (hg.trans_eq (by change _ = (X:ℝ)*(ramFee n * τ t ^ 4 * envelope X ^ (2^4)); ring))
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun r hr => ?_
    have hr1 := (mem_Icc.mp hr).1
    have h2 := tau_nn r
    by_cases hz : P.evalAt (t*r) = 0
    · rw [hz,abs_zero,mul_zero];positivity
    have ht1 := Nat.mul_pos ht hr1
    have h3 := tau_nn (t*r)
    refine (mul_le_mul (h _ hr1 hz) (hp.point _ ht1) (abs_nonneg _) h3).trans ?_
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h3 (tau_mul t r) 4) hc) ?_)
    · exact le_of_eq (by ring)
    exact le_of_eq (by ring)
  have hy := hp.size
  have hg := (abs_sub_le (X*P.first t) (∑ r ∈ Icc 1 X, P.evalAt (t*r)) 0)
  simp only [sub_zero,abs_mul,Nat.abs_cast] at hg
  have hj := mul_le_mul_of_nonneg_left
    (hg.trans (add_le_add (P.first_estimate t X hy) le_rfl)) h0
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < X by positivity)
  have h4 : ramPrice n = 2 * (ramFee n * ramEnv n ^ 16) := by unfold ramPrice ramFee; ring
  rw [h4]
  linarith only [hh,hm,hj]

#print axioms ram_one
#print axioms ram_fee_nn
#print axioms ram_price_nn
#print axioms tau_one
#print axioms Prepared.bound

end ZwsAudit.PrimeMark
end
