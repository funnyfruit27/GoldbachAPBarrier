import ZwsCheckPrimeMarkPayout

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

def closeKey (n l j h k u : ℕ) (δ : ℝ) (b : Signature) :=
  0 < reward n l j h k u b ∧
    |costAt n l j h k u b - reward n l j h k u b| ≤ δ * reward n l j h k u b
def matched (n l j h k u : ℕ) (δ : ℝ) :=
  (featured n l j h k).filter (closeKey n l j h k u δ)
def paid (n l j h k u : ℕ) (δ : ℝ) :=
  ∑ b ∈ matched n l j h k u δ, reward n l j h k u b

lemma near_total (hy : 65536 ≤ cut n 6) (hj : 6 ≤ j) (hz : 1 ≤ cut n j)
    (hu : u ≤ 15*l) (hd : 0 < δ) (h k : ℕ) :
    |paid n l j h k u δ - covered n l j h k u| ≤ granularError n l j h k u / δ := by
  have he : paid n l j h k u δ +
      ∑ b ∈ (featured n l j h k).filter (fun b => ¬ closeKey n l j h k u δ b),
        reward n l j h k u b = covered n l j h k u :=
    sum_filter_add_sum_filter_not ..
  rw [← he,sub_add_cancel_left,abs_neg,abs_of_nonneg (sum_nonneg fun b _ =>
    reward_pos hy hj hz hu h k b),le_div_iff₀' hd,mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (filter_subset ..) (fun b _ _ => abs_nonneg (costAt n l j h k u b - reward n l j h k u b)))
  intro b hb
  by_cases hp : 0 < reward n l j h k u b
  · exact le_of_not_gt fun hh => (mem_filter.mp hb).2 ⟨hp,hh.le⟩
  exact (mul_nonpos_of_nonneg_of_nonpos hd.le (le_of_not_gt hp)).trans (abs_nonneg _)

theorem detailed_cancellation (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      ∀ h k : ℕ, 0 < k → h+k ≤ l → ∀ u : ℕ, u ≤ 15*l →
        |covered n l j h k u - firstConst*2^u*capacityAt n| +
          granularError n l j h k u ≤ ε*capacityAt n := by
  have hd : 0 < ε/3 := by positivity
  filter_upwards [joint_small g hd,skipped_small g hd,pickup_law g hd] with l ha hb hc
  filter_upwards [ha,eventually_ge_atTop 6] with j hj h0
  filter_upwards [hj,hb,hc j h0,cut_ge_nat 6 65536,cut_ge_nat j 1]
    with n h1 h2 h3 hy hz ev m k hk hm u hu
  have ht := (match_cost hk n l j m u).trans (h1 ev m k hm)
  have hx := (shortfall hy h0 hz hu hm).trans (h2 ev u hu)
  refine (add_le_add ((abs_sub_le _ _ _).trans (add_le_add hx (h3 ev u hu))) ht).trans_eq ?_
  ring

theorem mass_matched (g : Global) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      ∀ h k : ℕ, 0 < k → h+k ≤ l → ∀ u : ℕ, u ≤ 15*l →
        |paid n l j h k u δ - firstConst*2^u*capacityAt n| ≤ ε*capacityAt n := by
  filter_upwards [detailed_cancellation g (show 0 < ε/2 by positivity),
    joint_small g (show 0 < δ*(ε/2) by positivity)] with l h1 h2
  filter_upwards [h1,h2,eventually_ge_atTop 6] with j h3 h4 hj
  filter_upwards [h3,h4,cut_ge_nat 6 65536,cut_ge_nat j 1] with n ha hb hy hz ev m k hk hm u hu
  have hx := (match_cost hk n l j m u).trans (hb ev m k hm)
  have hs := (near_total hy hj hz hu hd m k).trans ((div_le_iff₀' hd).mpr
    (by rw [← mul_assoc];exact hx : granularError n l j m k u ≤ δ * (ε/2*capacityAt n)))
  have ht : 0 ≤ granularError n l j m k u := sum_nonneg fun _ _ => abs_nonneg _
  have hw : |covered n l j m k u - firstConst*2^u*capacityAt n| ≤ ε/2*capacityAt n :=
    (le_add_of_nonneg_right ht).trans (ha ev m k hk hm u hu)
  exact (abs_sub_le _ _ _).trans ((add_le_add hs hw).trans_eq (by ring))

#print axioms near_total
#print axioms detailed_cancellation
#print axioms mass_matched

end ZwsAudit.PrimeMark
end
