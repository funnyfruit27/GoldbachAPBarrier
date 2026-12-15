import ZwsCheckPrimeMarkMovingTotal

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

def adjustable (n D : ℕ) (α : ℝ) (w : ℕ × ℕ → ℝ) :=
  ∀ v ∈ powerFamily n α, |w v| ≤ log n ^ D

def swingWeight (n p : ℕ) (α : ℝ) (w : ℕ × ℕ → ℝ) :=
  testAt (powerFamily n α) w n p * signedValue n p

def swingSum (n a b : ℕ) (α : ℝ) (w : ℕ × ℕ → ℝ) :=
  ∑ p ∈ tunedSet n a b, swingWeight n p α w

lemma swing_cost {w : ℕ × ℕ → ℝ} (hw : adjustable n D α w) (a b : ℕ) :
    |swingSum n a b α w| ≤ log n^D * familyCost n a b α := by
  simp only [swingSum,swingWeight,testAt,sum_mul,familyCost,Sweep.variation,mul_assoc]
  rw [sum_comm,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun v hv => ?_)
  rw [← mul_sum,abs_mul]
  exact mul_le_mul_of_nonneg_right (hw v hv) (abs_nonneg _)

theorem swing_rate (g : Global) (ha : α < 1/4) (A D : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ w, adjustable n D α w →
    ∀ a b, Piece n a b → |swingSum n a b α w| ≤ ε * logUnit n A := by
  filter_upwards [all_products g ha (A+D) he,logNatTop.eventually (eventually_gt_atTop 0)]
    with n hh hl ev w hw a b hb
  refine (swing_cost hw a b).trans ((mul_le_mul_of_nonneg_left (hh ev a b hb)
    (by positivity : 0 ≤ log n ^ D)).trans_eq ?_)
  rw [logUnit,logUnit,pow_add]
  field_simp

theorem unchanged_value (g : Global) (ha : α < 1/4) (A D : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ w, adjustable n D α w →
    ∀ a b, Piece n a b →
      |errorAt n a b -
        ∑ p ∈ tunedSet n a b, (1 + testAt (powerFamily n α) w n p)*signedValue n p| ≤
        ε * logUnit n A := by
  have hd : 0 < ε/2 := by positivity
  filter_upwards [swing_rate g ha A D hd,uniform_clean g A hd,test_exists 1 A]
    with n hh ht hv ev w hw a b hb
  have hs := hh ev w hw a b hb
  have hr : |errorAt n a b - ∑ p ∈ tunedSet n a b, signedValue n p| ≤
      ε/2 * logUnit n A := ht ev _ _ hv.1 a b hb
  simp only [add_mul,one_mul,sum_add_distrib]
  unfold swingSum swingWeight at hs
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hr,abs_le.mp hs]

#print axioms swing_cost
#print axioms swing_rate
#print axioms unchanged_value

end ZwsAudit.PrimeMark
end
