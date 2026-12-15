import ZwsCheckProductBoxLimit

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.ProductBox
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

lemma centres_in (y : ℕ) : centres y ⊆ Icc 1 (5*sizeAt y) := by
  intro h hh
  obtain ⟨hh1,hh2⟩ := mem_Ioc.mp hh
  exact mem_Icc.mpr ⟨by omega,hh2⟩

lemma sig_square (y : ℕ) :
    ∑ h ∈ centres y, sigma (2*h)^2 ≤ 40*(sizeAt y:ℝ) := by
  simp only [sigma_eq]
  refine (sum_le_sum_of_subset_of_nonneg (centres_in y) (fun _ _ _ => sq_nonneg _)).trans ?_
  refine (Nine.singular_second (5 * sizeAt y)).trans_eq ?_
  push_cast
  ring

lemma sig_linear (y : ℕ) :
    ∑ h ∈ centres y, sigma (2*h) ≤ 45*(sizeAt y:ℝ) := by
  have ht : ((centres y).card:ℝ) ≤ 5*(sizeAt y:ℝ) := by
    have h := card_le_card (centres_in y)
    rw [Nat.card_Icc,Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hu (h : ℕ) (_ : h ∈ centres y) : sigma (2*h) ≤ 1 + sigma (2*h)^2 := by
    nlinarith only [sq_nonneg (sigma (2*h)-1/2)]
  refine (sum_le_sum hu).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  linarith only [ht,sig_square y]

lemma sig_rich_sq (y : ℕ) :
    (∑ h ∈ rich y, sigma (2*h))^2 ≤ (rich y).card * (40*(sizeAt y:ℝ)) := by
  have h := sum_mul_sq_le_sq_mul_sq (rich y) (fun _ => (1:ℝ)) (fun h => sigma (2*h))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)).trans
      (sig_square y)) (Nat.cast_nonneg _))

#print axioms sig_square
#print axioms sig_linear
#print axioms sig_rich_sq

end ZwsAudit.ProductBox
end
