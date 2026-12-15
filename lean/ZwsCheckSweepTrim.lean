import ZwsCheckSweepRough

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Sweep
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
open ZwsAudit.Strip
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket} {F : Finset (ℕ × ℕ)} {f u : ℕ → ℝ} {w : ℕ × ℕ → ℝ} {v : ℕ × ℕ}

lemma remove_test (h : V ⊆ U) (F : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (n : ℕ) :
    |signedTest F w n U - signedTest F w n V| ≤
      ∑ p ∈ U \ V, |testAt F w n p * baseValue n (standard n) p| := by
  rw [signedTest,signedTest,testSum,testSum,← sum_sdiff_eq_sub h]
  exact abs_sum_le_sum_abs ..

theorem trim (hn : 4096 ≤ n) (hl : 1 ≤ log n) (ev : Even n) (hc : Controlled C)
    (hi : 5 ≤ i) (hz : 4 ≤ cut n i) (hf : Allowed n i k F) (hd : disk F w) (a b : ℕ) :
    |signedTest F w n (clipped n i a b) - signedTest F w n (modest n i a b)| ≤
      C * capacityAt n / (2:ℝ)^(i+1) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  let U := clipped n (i+1) a b \ modest n (i+1) a b
  have hh (p) (hp : p ∈ U) := (mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
  have ht (p) (hp : p ∈ U) : depthAt i ≤ Twins.peak n p := by
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hp
    have hr : ¬ Twins.peak n p ≤ depthAt (i+1) := fun h => hb (mem_filter.mpr ⟨ha,h⟩)
    unfold depthAt at *
    omega
  have he := hc hn hl ev (by omega : 4 ≤ i) hz U hh ht
  refine (remove_test (show modest n (i+1) a b ⊆ clipped n (i+1) a b from filter_subset ..) F w n).trans ?_
  refine le_trans ?_ he
  refine sum_le_sum fun p hp => ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right
    (test_price hf hd (hh p hp).1 (hh p hp).2.1) (abs_nonneg _)).trans (outer_bound ..)

#print axioms trim

end ZwsAudit.Sweep
end
