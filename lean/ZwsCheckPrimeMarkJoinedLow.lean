import ZwsCheckPrimeMarkLowLedger
import ZwsCheckPrimeMarkSharpRate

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

def firm (n l j : ℕ) := overlap n l j (precisionAt l)
def firmMass (n l j : ℕ) := overlapYield n l j (precisionAt l)

theorem overlap_bound (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      (readySet n l j).card * log n ^ 2 ≤ firmMass n l j +
        C/2^l * 2^primaryLevel l * capacityAt n := by
  obtain ⟨C,hC,h⟩ := compact_loss
  obtain ⟨K,hK,hh⟩ := right_total g
  refine ⟨8*C+8*K,by positivity,?_⟩
  filter_upwards [hh,eventually_ge_atTop 64] with l ha hl
  filter_upwards [ha,eventually_ge_atTop 6] with j hb hj
  filter_upwards [hb,h l (by omega),cut_ge_nat 6 65536,cut_ge_nat j 1,
    cut_ge_nat (secondLevel l) 4,logNatTop.eventually (eventually_ge_atTop (2*log 4))]
    with n hc hd hy hz hd' hL ev
  have ht := lost_price hl hy hj hz hd' hL (precision_pos l)
  have hx := ledger_fee (hc ev _ (quota_le l))
  have hs := low_spend (hd ev j)
  refine ht.trans ((add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 8))) hx).trans_eq ?_)
  unfold firmMass
  ring

theorem overlap_lower (g : Global) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      c * 2^primaryLevel l * capacityAt n ≤ firmMass n l j := by
  obtain ⟨c,hc,h⟩ := sparse_lower g
  obtain ⟨C,_,hh⟩ := overlap_bound g
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [h,hh,exp_gain (by positivity : 0 < c/2) C] with l ha hb ht
  filter_upwards [hb,eventually_ge_atTop 6] with j hj hj0
  filter_upwards [ha j hj0,hj,eventually_ge_atTop 2] with n h1 h2 hn ev
  have hx : C/2^l ≤ c/2 := (div_le_iff₀ (by positivity)).mpr ht
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx
    (by positivity : (0:ℝ) ≤ 2^primaryLevel l)) (capacity_nonneg hn ev)
  linarith only [h1 ev,h2 ev,hu]

#print axioms overlap_bound
#print axioms overlap_lower

end ZwsAudit.PrimeMark
end
