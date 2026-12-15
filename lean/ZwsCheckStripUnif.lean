import ZwsCheckStripSplit

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Strip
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem row_deviation (he : Squarefree e) (X : ℕ) :
    |rowSum e X - levelSum X| ≤ (∑ a ∈ extras e, coeff a) * levelSum X := by
  rw [abs_sub_comm,abs_le]
  constructor
  · have hu : rowSum e X ≤ (1 + ∑ a ∈ extras e, coeff a) * levelSum X := by
      rw [extra_total he,levelSum,rowSum,mul_sum]
      refine sum_le_sum fun s _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (coeff_sub _ _) (Nat.cast_nonneg _)
    linarith
  rw [levelSum,rowSum,← sum_sub_distrib,sum_mul]
  refine (sum_le_sum fun s _ => row_charge he s).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun a ha => share_upper (Nat.pos_of_mem_divisors (mem_erase.mp ha).2) X

lemma tau_order (ha : a ∈ e.divisors) : tau a ≤ tau e := by
  unfold tau
  refine Nat.cast_le.mpr (card_le_card (fun d hd => ?_))
  exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hd)
    (Nat.dvd_of_mem_divisors ha),(Nat.mem_divisors.mp ha).2⟩

lemma rough_charge (hz : 1 ≤ z) (he : beyond z e) :
    (∑ a ∈ extras e, coeff a) ≤ tau e ^ 2 / z := by
  have ht := tau_nn e
  have ha (a : ℕ) (ha : a ∈ extras e) : coeff a ≤ tau e / z := by
    obtain ⟨hne,hu⟩ := mem_erase.mp ha
    obtain ⟨q,hp,hd⟩ := Nat.exists_prime_and_dvd hne
    have hq := he q hp (dvd_trans hd (Nat.dvd_of_mem_divisors hu))
    have hl := hq.le.trans (Nat.le_of_dvd (Nat.pos_of_mem_divisors hu) hd)
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) (coeff_nonneg _)).trans
      ((coeff_price a).trans (tau_order hu))
  refine (sum_le_sum ha).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hw : ((extras e).card:ℝ) ≤ tau e :=
    Nat.cast_le.mpr (card_le_card (erase_subset _ _))
  exact (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ tau e / z)).trans_eq (by ring)

#print axioms row_deviation
#print axioms rough_charge

end ZwsAudit.Strip
end
