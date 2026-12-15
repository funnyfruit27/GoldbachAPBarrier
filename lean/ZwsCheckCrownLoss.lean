import ZwsCheckCrownMass

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Crown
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

lemma strong_charge (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ border n i)
    (h : (1/4-1/16)*capacityAt n ≤ -whole n i j) :
    capacityAt n / 8 ≤ -∑ p ∈ strong n i j, modelValue n p := by
  have hx : strong n i j ⊆ common n i j := filter_subset ..
  have hu : (common n i j \ strong n i j).card * log n^2 ≤ volume i * capacityAt n :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) (sq_nonneg _)).trans
      (common_size hn ev hz j)
  have hc : -(whole n i j - ∑ p ∈ strong n i j, modelValue n p) ≤ capacityAt n / 16 := by
    rw [whole,← sum_sdiff_eq_sub hx,← sum_neg_distrib]
    refine (sum_le_sum fun _ hp => weak_charge hp).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_left_comm]
    have ht := slope_pos i
    refine (mul_le_mul_of_nonneg_left hu ht.le).trans_eq ?_
    have h1 := volume_pos i
    unfold slopeAt
    field_simp
  linarith only [hc,h]

lemma secondary_square (n : ℕ) (U : Finset ℕ) :
    ∑ p ∈ U, log (n-p:ℕ)^2 ≤ U.card * log n ^ 2 := by
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => pow_le_pow_left₀ (log_nn _) (log_order (Nat.sub_le _ _)) 2

lemma strong_square (n i j : ℕ) :
    (-(∑ p ∈ strong n i j, modelValue n p))^2 ≤
    (∑ p ∈ common n i j, plain (standard n) p ^ 2) * ((strong n i j).card * log n ^ 2) := by
  rw [neg_sq]
  refine (sum_mul_sq_le_sq_mul_sq _ (plain (standard n)) (fun p => log (n-p:ℕ))).trans ?_
  exact mul_le_mul (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;positivity))
    (secondary_square _ _) (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

#print axioms strong_charge
#print axioms strong_square

end ZwsAudit.Crown
end
