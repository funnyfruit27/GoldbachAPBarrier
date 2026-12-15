import ZwsCheckPrimeMarkMovingLine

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

lemma log_step (hn : 1 ≤ n) (hp : p.Prime) (hb : 3*n ≤ 8*p) :
    log n - 1 ≤ log p := by
  have hx : (n:ℝ) ≤ 8/3 * p := by
    have hu : 3*(n:ℝ) ≤ 8*p := by exact_mod_cast hb
    linarith
  have ht : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hs : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh := Real.log_le_log hs hx
  rw [Real.log_mul (by norm_num) ht.ne'] at hh
  have hr : Real.log (8/3) < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<8/3)).mpr
      ((by norm_num : (8:ℝ)/3 < 2.7182818283).trans Real.exp_one_gt_d9)
  linarith only [hh,hr]

lemma relative_count (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1-ε)*centerVolume n ≤ n*centralMass n := by
  filter_upwards [eventually_ge_atTop 1,logNatTop.eventually (eventually_ge_atTop 1),
    logNatTop.eventually (eventually_ge_atTop (2/ε))] with n hn hl ht
  rw [prime_total hn,centerVolume,mul_left_comm (1-ε),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨ha,hb,hc⟩ := mem_filter.mp hp
  obtain ⟨h1,h2⟩ := (central_mem hn).mp ha
  have hx := log_step hn hb h1
  have hy := log_step hn hc (by omega)
  refine le_trans ?_ (mul_le_mul hx hy (sub_nonneg.mpr hl) (log_nn p))
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp ht) (log_nn n)]

def CountRoom : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, Even n →
    (lead+δ) * capacityAt n < (primeCenters n).card * log n^4

lemma fourth_iff (hl : 0 < log n) (T : ℝ) :
    T*capacityAt n < (primeCenters n).card * log n^4 ↔ T*logUnit n 2 < centerVolume n := by
  rw [logUnit,centerVolume,← mul_div_assoc,div_lt_iff₀ (by positivity),mul_assoc _ (log n^2),
    ← pow_add]

#print axioms log_step
#print axioms relative_count
#print axioms fourth_iff

end ZwsAudit.PrimeMark
end
