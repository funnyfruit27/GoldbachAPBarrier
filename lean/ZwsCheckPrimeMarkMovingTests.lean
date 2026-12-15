import ZwsCheckPrimeMarkMovingCost
import ZwsCheckPrimeMarkMovingRange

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

variable {F : Finset (ℕ × ℕ)} {w : ℕ × ℕ → ℝ}

lemma chosen_signed (hw : Piece n a b) (F : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (y : ℕ) :
    signedTest F w n (chosen n y a b) =
    testSum F w n (arena n a b) (fun p =>
      baseValue n (standard n) p * duplex n p (survival y)) := by
  rw [signedTest,testSum,chosen,sum_filter,testSum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨ha,hb⟩ := mem_Ioo.mp (contained_all hw hp)
  split
  · rename_i hh
    rw [pass_present hh,mul_one]
  rename_i hh
  rw [pass_absent ha hb hh,mul_zero,mul_zero]

lemma signed_gate (hc : TailBound n C) (hy : 4 ≤ cut n i) (hw : Piece n a b) (h : ℕ)
    (hf : Allowed n i k F) (hd : disk F w) :
    |roughTest F w n a b (gate (cut n i) h) - signedTest F w n (chosen n (cut n i) a b)| ≤
      2 * tailCost n h C := by
  rw [chosen_signed hw,roughTest,testSum,testSum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (gate_sum hc hy (contained_all hw) h))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp1,hp2⟩ := mem_Ioo.mp (contained_all hw hp)
  rw [← mul_sub,← mul_sub,abs_mul,abs_mul,lossAt,mul_assoc]
  exact mul_le_mul_of_nonneg_right (test_price hf hd hp1 hp2) (by positivity)

lemma signed_peak (hc : TailBound n C) (hy : 4 ≤ cut n i) (a b h : ℕ)
    (hf : Allowed n i k F) (hd : disk F w) :
    |signedTest F w n (chosen n (cut n i) a b) - signedTest F w n (lowPeak n (cut n i) h a b)| ≤
      tailCost n h C := by
  let S := chosen n (cut n i) a b \ lowPeak n (cut n i) h a b
  have hh (p) (hp : p ∈ S) := to_four hy (mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
  have ht (p) (hp : p ∈ S) : h ≤ peak n p := by
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hp
    exact (lt_of_not_ge (fun he => hb (mem_filter.mpr ⟨ha,he⟩))).le
  have hu : lowPeak n (cut n i) h a b ⊆ chosen n (cut n i) a b := filter_subset ..
  refine (remove_test hu F w n).trans ?_
  refine le_trans (sum_le_sum fun p hp => ?_) (tail_sum hc hh ht)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (test_price hf hd (hh p hp).1 (hh p hp).2.1)
    (abs_nonneg _)).trans (outer_bound ..)

lemma signed_point (hf : Allowed n i k F) (hd : disk F w)
    (hp : p ∈ lowPeak n (cut n i) h a b) :
    |testAt F w n p| ≤ (4:ℝ)^h := by
  obtain ⟨hh,ht⟩ := mem_filter.mp hp
  have hm := (mem_filter.mp hh).2
  refine (test_price hf hd hm.1 hm.2.1).trans ?_
  have h1 := (room_le (cut n i) p).trans ((le_max_left ..).trans ht)
  have h2 := (room_le (cut n i) (n-p)).trans ((le_max_right ..).trans ht)
  rw [duplex,spanCost,spanCost,show (4:ℝ) = 2*2 by norm_num,mul_pow]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) h1)
    (pow_le_pow_right₀ (by norm_num) h2) (by positivity) (by positivity)

#print axioms chosen_signed
#print axioms signed_gate
#print axioms signed_peak
#print axioms signed_point

end ZwsAudit.PrimeMark
end
