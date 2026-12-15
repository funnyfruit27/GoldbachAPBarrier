import ZwsCheckPrimeMarkMovingFamily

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

def tunedSet (n a b : ℕ) := cleanCore n (tunedCut n) (sweepDepth n) a b
def signedValue (n : ℕ) := baseValue n (standard n)
def powerFamily (n : ℕ) (α : ℝ) := family ⌊(n:ℝ)^α⌋₊
def familyCost (n a b : ℕ) (α : ℝ) :=
  Sweep.variation (powerFamily n α) n (tunedSet n a b) (signedValue n)

theorem all_products (g : Global) (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
      familyCost n a b α ≤ ε * logUnit n A := by
  obtain ⟨k,hk⟩ := span_covers ha
  filter_upwards [hk,moving_variation g k A he,broad_family k,test_exists k A]
    with n hh hu hf ht ev a b hw
  have hc := hu ev _ _ ht a b hw _ (hf _)
  rw [← discard_invalid] at hc
  have hs : powerFamily n α ⊆ family (spanLimit n k) := by
    intro v hv
    obtain ⟨hl,hr⟩ := family_iff.mp hv
    exact family_iff.mpr ⟨hl,hr.trans hh⟩
  exact (sum_le_sum_of_subset_of_nonneg hs
    (f:=fun v => |∑ p ∈ tunedSet n a b, Sweep.flag n p v * signedValue n p|)
    (fun _ _ _ => abs_nonneg _)).trans hc

theorem all_products_absolute (g : Global) (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
      familyCost n a b α ≤ ε * ((n:ℝ) / log n ^ A) := by
  obtain ⟨c,hc,h⟩ := Deletion.sigma_bound
  filter_upwards [all_products g ha (A+1) (mul_pos he hc),h,
    logNatTop.eventually (eventually_gt_atTop 0)] with n hv hb hL ev a b hw
  have hu : c*sigma n ≤ log n := (hb ev).trans (Real.log_le_self hL.le)
  refine (hv ev a b hw).trans ?_
  rw [logUnit,pow_succ,capacityAt,div_mul_eq_div_div,← mul_div_assoc,div_le_iff₀ hL,
    ← mul_div_assoc,← mul_div_assoc ε,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ε*n)]) (by positivity)

#print axioms all_products
#print axioms all_products_absolute

end ZwsAudit.PrimeMark
end
