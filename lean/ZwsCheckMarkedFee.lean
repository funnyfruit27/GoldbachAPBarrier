import ZwsCheckMarkedBudget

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

lemma product_room (h : Ready n Q C T) (hw : Piece n a b) (he : e ≤ Q) :
    e*(8*Q) ≤ reverseCut n b := by
  have hv := ((hw.back (by have := h.big;omega)).frame h.big h.high).lower
  have ht := (Real.le_sqrt (by positivity : (0:ℝ) ≤ ↑(8*Q:ℕ)) (Nat.cast_nonneg n)).mp h.small
  have ht' : (8*Q)^2 ≤ n := by exact_mod_cast ht
  have hh : 8 * (Q*(8*Q)) ≤ n := by rw [show 8 * (Q*(8*Q)) = (8*Q)^2 by ring];exact ht'
  exact (Nat.mul_le_mul_right _ he).trans (by omega)

theorem first_side (h : Ready n Q C T) (hw : Piece n a b) (he : e ∈ Icc 2 Q)
    (hc : costs n e Q T) :
    |bothAt n a b Q e 1| ≤ fee n * bill n a b Q C T := by
  have hh := mem_Icc.mp he
  exact summed h hw hh.1 hh.2 (product_room h hw hh.2) hc

lemma joint_fee (n Q : ℕ) : jointCost n Q ≤ 1568 * envelope n ^ 4 * Q := by
  have h1 : 0 ≤ toll n * testCost n Q := by
    have := env_nn n;unfold toll testCost;positivity
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (log_env n)
    (by norm_num : (0:ℝ) ≤ 2)) h1).trans_eq (by unfold testCost toll;push_cast;ring)

theorem uniform (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ Q, permitted n Q → ∀ a b, Piece n a b →
    (∀ e ∈ Icc 2 Q, |bothAt n a b Q e 1| ≤ Tune.loss n Q a b ε) ∧
    (∀ e d, 1 < e → 1 < d → e*d ≤ Q → |bothAt n a b Q e d| ≤ (n:ℝ)^ε * Q) ∧
    (∑ d ∈ Icc 2 Q, |bothAt n a b Q 1 d| ≤ Tune.loss n Q a b ε) := by
  filter_upwards [set_mark g he,divisor_saving g he,
    env_small 4 (by norm_num : (0:ℝ) ≤ 1568) he] with n hs hd ht ev Q hq a b hw
  obtain ⟨_,_,h,hx,hb⟩ := hs ev _ hq
  refine ⟨fun e hh => (first_side h hw hh (hx e hh)).trans (hb a b),?_,?_⟩
  · intro e d he hd hy
    exact (joint h hw he hd hy).trans ((joint_fee n Q).trans
      (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)))
  refine le_trans (le_of_eq ?_) (hd ev _ hq a b hw)
  refine sum_congr rfl fun d _ => ?_
  simp only [bothAt,divisibleValue,sum_filter,divides,one_dvd,ite_true,one_mul,ite_mul,zero_mul]

#print axioms product_room
#print axioms first_side
#print axioms joint_fee
#print axioms uniform

end ZwsAudit.Marked
end
