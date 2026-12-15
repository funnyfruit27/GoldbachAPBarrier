import ZwsCheckTwinsRoot

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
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
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma segment_bound (hm : 1 ≤ m) (hd : 1 ≤ d) (hc : m.Coprime d) (c r h : ℕ) :
    |((segment (path h m c) d r).card:ℝ) - (segment (stem h) d r).card / (m:ℝ)| ≤ 4 := by
  obtain ⟨x,hx,hy⟩ := Nat.chineseRemainder hc c r
  have H : segment (path h m c) d r = segment (stem h) (m*d) x := by
    rw [segment,path,filter_filter,segment]
    refine filter_congr fun p _ => ?_
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact and_congr ⟨fun hv => hv.trans hx.symm,fun hv => hv.trans hx⟩
      ⟨fun hv => hv.trans hy.symm,fun hv => hv.trans hy⟩
  rw [H]
  have h1 := Zero.count_interval (Nat.mul_pos hm hd) (Nat.zero_le h) x
  have h2 := Zero.count_interval hd (Nat.zero_le h) r
  have h3 : |((segment (stem h) d r).card:ℝ) / m - expected 0 h / (m*d:ℕ)| ≤ 2 := by
    rw [Nat.cast_mul,mul_comm (m:ℝ),← div_div,← sub_div,abs_div,Nat.abs_cast]
    exact div_le_of_le_mul₀ (by positivity) (by norm_num) (h2.trans
      (le_mul_of_one_le_right (by norm_num) (by exact_mod_cast hm : (1:ℝ) ≤ m)))
  rw [abs_sub_comm] at h3
  exact (abs_sub_le _ (expected 0 h / (m*d:ℕ)) _).trans ((add_le_add h1 h3).trans (by norm_num : (2:ℝ)+2≤4))

lemma compare_roots (hm : 1 ≤ m) (hd : 1 ≤ d) (hc : m.Coprime d) (c h : ℕ) :
    |(((path h m c).filter (d ∣ foot h ·)).card:ℝ) -
       ((stem h).filter (d ∣ foot h ·)).card / (m:ℝ)| ≤ 4*d := by
  rw [count_roots hd (show path h m c ⊆ stem h from filter_subset ..),
    count_roots hd (Subset.refl (stem h)),sum_div,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun r _ => segment_bound hm hd hc c r h).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_comm]
  have hb : (testing h d).card ≤ d := (card_le_card (filter_subset ..)).trans_eq (card_range _)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) (by norm_num)

#print axioms segment_bound
#print axioms compare_roots

end ZwsAudit.Twins
end
