import ZwsCheckMarkedVariation

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem miss (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
    ∀ a b, Piece n a b →
    |bothValue n 3 a b| + nonemptyCost n a b (standard n) (wheel n 3) (wheel n 3)
      ≤ (1+ε)*limitMass n := by
  filter_upwards [all_primes g 3,Rougher.precise (by positivity : 0 < ε * (2/3)),
    eventually_ge_atTop 1] with n h hp hn ev hm a b hw
  have h1 := h ev a b hw
  have h2 : exactPairs n a b ≤ limitMass n :=
    (one_piece hn hw).trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have h3 := Windows.pair_nonnegative n a b
  have h4 := abs_le.mp (le_sub_iff_add_le.mpr h1)
  rw [add_mul,one_mul,← le_sub_iff_add_le,abs_le]
  exact ⟨by linarith only [h4.2,h2,h3,hp ev],by linarith only [h4.1,h2,hp ev]⟩

def hostile (n a b Q M K : ℕ) :=
  ((arena n a b).filter (fun p => p.gcd M = 1 ∧ (n-p).gcd K = 1)).filter
    (fun p => profile Q p < 0)

lemma hostile_upper (n a b Q M K : ℕ) :
    -jointCell n a b Q M K 1 1 ≤
      -(∑ p ∈ hostile n a b Q M K, baseValue n Q p) := by
  apply neg_le_neg
  rw [hostile,sum_filter]
  refine sum_le_sum fun p _ => ?_
  unfold baseValue
  split
  · exact le_rfl
  rename_i h
  exact mul_nonneg (le_of_not_gt h) (log_nn _)

def suspects (n : ℕ) := hostile n (start n) (stop n) (standard n) (wheel n 3) (wheel n 3)

theorem necessary (g : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
    (n:ℝ)*sigma n/8 ≤ -∑ p ∈ suspects n, baseValue n (standard n) p := by
  filter_upwards [miss g zero_lt_one, eventually_ge_atTop 72,
    logNatTop.eventually (eventually_ge_atTop 64),logNatTop.eventually (eventually_ge_atTop mass)]
    with n h hn hl hh ev hm
  have hc := h ev hm _ _ (full n)
  have hb := nonempty_nn n (start n) (stop n) (standard n) (wheel n 3) (wheel n 3)
  have ha := (le_add_of_nonneg_right hb).trans hc
  have hu := (abs_le.mp ha).2
  rw [bothValue,common] at hu
  have ht : ZwsAudit.threshold n ≤ sigma n / 32 := by
    have hk : log n ≤ (ZwsAudit.k n:ℝ) := by
      rw [ZwsAudit.k,Nat.cast_max]
      apply le_max_of_le_right
      nlinarith only [Nat.lt_floor_add_one (log n ^ 2),hl]
    have hp : 0 < (ZwsAudit.k n:ℝ) := by linarith
    have hs := zero_le_one.trans (sigma_ge (by omega : 2 ≤ n) ev)
    rw [ZwsAudit.threshold,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right (hh.trans hk) hs]
  have hw : (n:ℝ) ≤ 5 * Tune.length (start n) (stop n) := by
    rw [Tune.length,Nat.card_Ioc]
    exact_mod_cast (show n ≤ 5 * (stop n - start n) by unfold Coupled.stop Coupled.start;omega)
  have hs := zero_le_one.trans (sigma_ge (by omega : 2 ≤ n) ev)
  rw [opportunity,limitMass] at hu
  refine le_trans ?_ (hostile_upper n (start n) (stop n) (standard n) (wheel n 3) (wheel n 3))
  linarith only [hu,mul_le_mul_of_nonneg_right hw hs,
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n),mul_nonneg (Nat.cast_nonneg n) hs]

#print axioms miss
#print axioms hostile_upper
#print axioms necessary

end ZwsAudit.Marked
end
