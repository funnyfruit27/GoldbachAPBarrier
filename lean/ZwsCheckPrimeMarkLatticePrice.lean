import ZwsCheckPrimeMarkLatticeGate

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

local notation "τ" => Rougher.tau

def gateValue (n D p : ℕ) :=
  lapseX n D p * survivor (sweepDepth n) (tunedCut n) p

def logPrices (n : ℕ) := ∀ d ∈ Icc 1 n, |edgeA (standard n) d| ≤ log n ^ 4 ∧
    |edgeB (standard n) d| ≤ log n ^ 4

lemma ratio_price (hc : logPrices n) (hp : 0 < p) (hd : D ≤ n) :
    |leanRatio (standard n) D p| ≤ 2 * log n ^ 4 * τ p := by
  have ha := stencil_cap (D:=D) hp (fun d h => (hc d (Icc_subset_Icc_right hd h)).1)
    (by positivity)
  have hb := stencil_cap (D:=D) hp (fun d h => (hc d (Icc_subset_Icc_right hd h)).2)
    (by positivity)
  rw [leanRatio]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg (invLog_nn _)]
  have hh := mul_le_of_le_one_right (abs_nonneg (stencil D (edgeB (standard n)) p)) (invLog_le p)
  linarith only [ha,hb,hh]

lemma lapse_ratio (hl : 1 ≤ log p) (D n : ℕ) :
    lapseX n D p = log p * (leanRatio (standard n) (8*standard n) p -
      leanRatio (standard n) D p) * leanRatio (standard n) D p := by
  rw [lapse_factor hl,edgeRemainder,lean_ratio hl,lean_ratio hl,full_profile]
  have hp : log p ≠ 0 := by linarith
  field_simp

lemma gate_price (hn : 4096 ≤ n) (hz : 1 ≤ tunedCut n) (hc : logPrices n)
    (hp : 0 < p) (ht : p ≤ n) (hl : 1 ≤ log p) (hd : D ≤ 8*standard n) :
    |gateValue n D p| ≤ 8 * log n ^ 9 * τ p^3 := by
  have hq := (standard_upper hn).1
  have ha := ratio_price hc hp hq
  have hb := ratio_price hc hp (hd.trans hq)
  have hh := (abs_sub (leanRatio (standard n) (8*standard n) p)
    (leanRatio (standard n) D p)).trans (add_le_add ha hb)
  rw [gateValue,lapse_ratio hl,abs_mul,abs_mul,abs_mul,abs_of_nonneg (log_nn p)]
  have h1 := mul_le_mul (log_order ht) hh (abs_nonneg _) (log_nn _)
  have h2 := mul_le_mul h1 hb (abs_nonneg _) (mul_nonneg (log_nn _)
    ((abs_nonneg _).trans hh))
  refine (mul_le_mul h2 (binomial_cap hp hz _) (abs_nonneg _)
    ((mul_nonneg (mul_nonneg (log_nn _) (abs_nonneg _)) (abs_nonneg _)).trans h2)).trans_eq ?_
  ring

#print axioms ratio_price
#print axioms lapse_ratio
#print axioms gate_price

end ZwsAudit.PrimeMark
end
