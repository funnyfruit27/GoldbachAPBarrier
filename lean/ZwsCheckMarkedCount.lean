import ZwsCheckMarkedCut

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem abundant (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
    (n:ℝ) * sigma n / (16 * log n ^ (2+ε:ℝ)) ≤ (distinct n).card := by
  filter_upwards [many_both g he,range_lower 3 32 (2+ε),
    (Real.tendsto_log_atTop.comp logNatTop).eventually (eventually_ge_atTop 1),
    logNatTop.eventually (eventually_gt_atTop 0),eventually_ge_atTop 4096]
    with n hm hs hl ht hn ev hc
  have h1 : useful n (2*3+91) (rangeLimit n 3) := allowed hn hl _
  have h2 := repeated hn h1.1 h1.2.1
  have hz : 0 < (rangeLimit n 3:ℝ) := by exact_mod_cast h1.1
  have h3 : 32 * ((n:ℝ)/rangeLimit n 3) * log n ^ (2+ε:ℝ) ≤ n := by
    field_simp
    linarith only [hs]
  have hx := sigma_ge (by omega : 2 ≤ n) ev
  rw [div_le_iff₀ (by positivity)]
  linarith only [hm ev hc,h3,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht.le (2+ε))]

#print axioms abundant

end ZwsAudit.Marked
end
