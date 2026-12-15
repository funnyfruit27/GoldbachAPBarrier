import ZwsCheckPrimeMarkInversion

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

lemma subset_series (U : Finset ℕ) (C : ℝ) :
    (∑ V ∈ U.powerset, C^V.card) = (1+C)^U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert q U hq ih =>
    rw [sum_powerset_insert hq,card_insert_of_notMem hq,pow_succ,← ih]
    rw [mul_add,mul_one,sum_mul]
    congr 1
    refine sum_congr rfl fun V hV => ?_
    rw [card_insert_of_notMem (fun h => hq (mem_powerset.mp hV h)),pow_succ]

lemma diff_bound (f : Finset ℕ → ℝ) (hc : 0 ≤ C) (hf : ∀ U, |f U| ≤ C)
    (hs : prefixStable h f) (hZ : 1 ≤ Z) (U : Finset ℕ) :
    |diffAt f U| ≤ 2*C*Z^h*(1+1/Z)^U.card := by
  have hz : 0 < Z := by linarith only [hZ]
  have hu : 1 ≤ 1+1/Z := le_add_of_nonneg_right (by positivity)
  by_cases he : U.Nonempty
  · let q := U.max' he
    have hh : q ∈ U := max'_mem ..
    have ht : q ∉ U.erase q := notMem_erase _ _
    have hl : ∀ r ∈ U.erase q, r < q := fun r hr =>
      lt_of_le_of_ne (le_max' _ _ (mem_erase.mp hr).2) (mem_erase.mp hr).1
    rw [← insert_erase hh,diffAt_insert ht,insert_erase hh]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu
      (card_le_card (erase_subset q U))) (by positivity : 0 ≤ 2*C*Z^h))
    rw [← subset_series,mul_sum]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun V hV => ?_)
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    dsimp only
    by_cases hv : h ≤ V.card
    · rw [hs V q (fun r hr => hl r (mem_powerset.mp hV hr)) hv,sub_self,abs_zero]
      positivity
    have hx : 1 ≤ Z^h*(1/Z)^V.card := by
      rw [one_div,inv_pow,← div_eq_mul_inv,one_le_div (by positivity)]
      exact pow_le_pow_right₀ hZ (lt_of_not_ge hv).le
    rw [mul_assoc (2*C)]
    refine (abs_sub ..).trans ((add_le_add (hf _) (hf _)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left hx hc]
  rw [not_nonempty_iff_eq_empty.mp he,diffAt_empty,card_empty,pow_zero,mul_one]
  exact (hf _).trans (by linarith only [hc,mul_le_mul_of_nonneg_left (one_le_pow₀ hZ (n:=h)) hc])

#print axioms subset_series
#print axioms diff_bound

end ZwsAudit.PrimeMark
end
