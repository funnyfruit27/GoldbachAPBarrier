import ZwsCheckStripRow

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

lemma share_upper (ha : 1 ≤ a) (X : ℕ) :
    (∑ s ∈ Icc 1 X, if a ∣ s then coeff s else 0) ≤ coeff a * levelSum X := by
  rw [← sum_filter,levelSum,mul_sum]
  have he : (Icc 1 X).filter (fun s => a ∣ s) = (Icc 1 (X/a)).image (fun u => a*u) := by
    ext s
    constructor
    · intro h
      obtain ⟨hs,hv⟩ := mem_filter.mp h
      obtain ⟨h1,h2⟩ := mem_Icc.mp hs
      exact mem_image.mpr ⟨s/a,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hv) ha,
        Nat.div_le_div_right h2⟩,Nat.mul_div_cancel' hv⟩
    intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    obtain ⟨h1,h2⟩ := mem_Icc.mp hu
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha h1,
      (Nat.mul_comm _ _).trans_le ((Nat.le_div_iff_mul_le ha).mp h2)⟩,dvd_mul_right _ _⟩
  rw [he,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ha h)]
  refine (sum_le_sum fun u _ => coeff_sub a u).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.div_le_self _ _))
    fun _ _ _ => mul_nonneg (coeff_nonneg _) (coeff_nonneg _)

lemma row_charge (he : Squarefree e) (s : ℕ) :
    coeff s - e * coeff (e*s) ≤
      ∑ a ∈ extras e, if a ∣ s then coeff s else 0 := by
  have h0 (a : ℕ) : 0 ≤ (if a ∣ s then coeff s else 0) := by
    split
    · exact coeff_nonneg _
    norm_num
  by_cases h : e.Coprime s
  · refine le_trans ?_ (sum_nonneg (fun a _ => h0 a))
    rw [coeff_mul h,← mul_assoc,← extra_total he]
    have hh := sum_nonneg (s:=extras e) fun a _ => coeff_nonneg a
    nlinarith [mul_nonneg hh (coeff_nonneg s)]
  have hm : Nat.gcd e s ∈ extras e :=
    mem_erase.mpr ⟨h,Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left e s,he.ne_zero⟩⟩
  have ht := single_le_sum (s:=extras e) (fun a _ => h0 a) hm
  rw [ite_eq_left (Nat.gcd_dvd_right _ _)] at ht
  exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (coeff_nonneg _))).trans ht

#print axioms share_upper
#print axioms row_charge

end ZwsAudit.Strip
end
