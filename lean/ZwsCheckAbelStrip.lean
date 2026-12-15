import ZwsCheckAbelJBound

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Abel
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
open ZwsAudit.Pivot hiding Remaining
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma divisors_in (hd : d ∈ words z Q) (ha : a ∣ d) : a ∈ words z Q := by
  obtain ⟨hu,hf,hz⟩ := mem_filter.mp hd
  obtain ⟨h1,h2⟩ := mem_Icc.mp hu
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos ha h1,(Nat.le_of_dvd h1 ha).trans h2⟩,
    hf.squarefree_of_dvd ha,fun p hp hv => hz _ hp (hv.trans ha)⟩

lemma in_word (ha : a ∈ words z Q) : a ∈ Icc 1 Q := (mem_filter.mp ha).1

lemma strip_one (_hp : p ∈ Nat.primesLE Q) (F : ℕ → ℝ) (hF : ∀ d, 0 ≤ F d) :
    (∑ d ∈ words z Q with p ∣ d, log p * ((d:ℝ)⁻¹ * F d)) ≤
      ∑ a ∈ words z Q with p ≤ Q/a, (a:ℝ)⁻¹ * (primeWeight p * F (a*p)) := by
  have hx (d : ℕ) (hd : d ∈ (words z Q).filter (p ∣ ·)) :
      d/p*p = d := Nat.div_mul_cancel (mem_filter.mp hd).2
  refine sum_le_sum_of_injOn (fun d => d/p) ?_ ?_ ?_ ?_
  · intro a ha b hb he
    exact (hx a ha).symm.trans ((congrArg (· * p) he).trans (hx b hb))
  · refine image_subset_iff.mpr fun d hd => ?_
    obtain ⟨ha,hv⟩ := mem_filter.mp hd
    have ht := divisors_in ha (Nat.div_dvd_of_dvd hv)
    refine mem_filter.mpr ⟨ht,(Nat.le_div_iff_mul_le (mem_Icc.mp (in_word ht)).1).mpr ?_⟩
    rw [mul_comm p,hx d hd]
    exact (mem_Icc.mp (in_word ha)).2
  · intro d hd
    rw [hx d hd,primeWeight]
    have he : ((d/p:ℕ):ℝ)*(p:ℝ) = d := by exact_mod_cast hx d hd
    rw [← he,mul_inv]
    exact le_of_eq (by ring)
  intro a _ _
  exact mul_nonneg (by positivity) (mul_nonneg (wt_nn _) (hF _))

#print axioms divisors_in
#print axioms strip_one

end ZwsAudit.Abel
end
