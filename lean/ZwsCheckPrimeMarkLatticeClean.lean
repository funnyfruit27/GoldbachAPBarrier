import ZwsCheckPrimeMarkLatticeSum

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

lemma gate_clearance (he : 0 < ε) (hl : 1 ≤ log n)
    (hq : 256*logScale^128/ε ≤ log n) (A : ℕ) :
    256 * n * log n ^ 18 * envelope n ^ 128 ≤
      log n ^ (A+147) * (ε * ((n:ℝ)/log n^A)) := by
  have h1 : 0 < log n := by linarith
  have h2 : 256*logScale^128 ≤ log n*ε := (div_le_iff₀ he).mp hq
  have ha := pow_le_pow_left₀ (env_nn _) (env_compare hl) 128
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 256*n*log n^18)).trans ?_
  rw [mul_pow,pow_add]
  have hh := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (n:ℝ) * log n ^ 146)
  rw [show log n ^ A * log n ^ 147 * (ε * ((n:ℝ)/log n^A)) =
    log n ^ 147 * ε * n by field_simp]
  linarith only [hh]

theorem gate_rate (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ D ∈ Icc 1 (8*standard n), ∀ H ∈ Icc 1 (8*standard n),
      |gateBill n D H - duoBill n D H| ≤ ε * ((n:ℝ)/log n^A) := by
  filter_upwards [edge_available,eventually_ge_atTop 4096,huge_scale (A+147),
    logNatTop.eventually (eventually_ge_atTop 1),
    logNatTop.eventually (eventually_ge_atTop (256*logScale^128/ε)),test_exists 1 0]
    with n hc hn ht hl hv hs D hd H hh
  have h1 : 0 < log n := by linarith
  have hz : 1 ≤ tunedCut n := (Nat.one_le_pow _ _ (by decide : 1 ≤ 2)).trans hs.2.2
  have hu : tunedCut n ≤ n := cut_below n _
  exact le_of_mul_le_mul_left ((charged_error hn hz hu hc (by positivity) ht.1 ht.2 hd hh).trans
    (gate_clearance he hl hv A)) (by positivity : 0 < log n^(A+147))

#print axioms gate_clearance
#print axioms gate_rate

end ZwsAudit.PrimeMark
end
