import ZwsCheckPrimeMarkBanded
import ZwsCheckPrimeMarkAverageCap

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

lemma opportunity_box (hn : 2 ≤ n) (ev : Even n) :
    0 ≤ opportunity n (start n) (stop n) ∧
      opportunity n (start n) (stop n) ≤ capacityAt n := by
  have hs := zero_le_one.trans (sigma_ge hn ev)
  rw [opportunity,capacityAt,mul_comm (sigma n),Tune.length,Nat.card_Ioc]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) hs,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by unfold stop;omega)) hs⟩

theorem collective_bounded (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      |collective n l j| ≤ C*capacityAt n := by
  obtain ⟨C,hC,ht⟩ := full_upper
  refine ⟨C+2,by positivity,?_⟩
  filter_upwards [self_transfer g (by norm_num : (0:ℝ) < 1)] with l hl
  filter_upwards [hl] with j hj
  filter_upwards [hj,ht,eventually_ge_atTop 2] with n hx hu hn ev
  obtain ⟨ha,hb⟩ := abs_le.mp (hx ev)
  obtain ⟨he,hf⟩ := opportunity_box hn ev
  have hg : 0 ≤ n * centralMass n := by
    rw [← total_pair (by omega : 1 ≤ n),half_character]
    exact sum_nonneg fun _ _ => pair_nn .. 
  have hv := capacity_nonneg hn ev
  exact abs_le.mpr ⟨by linarith only [hb,hf,hg,mul_nonneg hC.le hv],
    by linarith only [ha,he,hu ev,hv]⟩

lemma deficit (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      centralMass n ≤ ZwsAudit.threshold n →
      (1/4-ε)*capacityAt n ≤ -collective n l j := by
  have hd : 0 < ε/3 := by positivity
  filter_upwards [self_transfer g hd] with l hl
  filter_upwards [hl] with j hj
  filter_upwards [hj,full_size hd,mass_decays hd] with n hx ha hm ev hh
  have hv := (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n (α:=ℝ))).trans (hm ev).le
  linarith only [(abs_le.mp (hx ev)).1,hv,ha ev]

#print axioms opportunity_box
#print axioms collective_bounded
#print axioms deficit

end ZwsAudit.PrimeMark
end
