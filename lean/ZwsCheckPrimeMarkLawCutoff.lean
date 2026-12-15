import ZwsCheckPrimeMarkPolarMain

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

def unitFraction (M : ℕ) := (M.totient:ℝ) / M
def lawMod (n : ℕ) (α : ℝ) := (powerAt n α).factorial
def cutEdge := Real.exp (-Real.eulerMascheroniConstant) / 2

lemma fraction_pos (hm : 0 < M) : 0 < unitFraction M := by
  have h1 := Nat.totient_pos.mpr hm
  unfold unitFraction
  positivity

lemma law_pos (n : ℕ) (α : ℝ) : 0 < lawMod n α := Nat.factorial_pos _

lemma fact_primes (R : ℕ) : R.factorial.primeFactors = Nat.primesLE R := by
  ext p
  rw [Nat.mem_primeFactors,Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2.1,h.1⟩,
    fun h => ⟨h.2,h.2.dvd_factorial.mpr h.1,(Nat.factorial_pos _).ne'⟩⟩

lemma fact_fraction (R : ℕ) : unitFraction R.factorial = Sieve.base (Nat.primesLE R) := by
  have h := Nat.factorial_pos R
  rw [unitFraction,Balance.totient_formula,fact_primes,mul_div_cancel_left₀ _ (by positivity)]

lemma cut_edge_quarter : 1/4 < cutEdge := by
  have hg : Real.eulerMascheroniConstant < log 2 :=
    Real.eulerMascheroniConstant_lt_two_thirds.trans (by linarith [Real.log_two_gt_d9])
  have hh := Real.exp_lt_exp.mpr (neg_lt_neg hg)
  rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)] at hh
  unfold cutEdge
  linarith only [hh]

lemma scaled_unit_limit (ha : 0 < α) :
    Tendsto (fun n : ℕ => log n * unitFraction (lawMod n α))
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant) / α)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^α) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hh := (mertens_third_theorem_tendsto.comp ht).div_const α
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply,lawMod,powerAt,fact_fraction,Sieve.base,
    Real.log_rpow (show 0 < (n:ℝ) by positivity)]
  field_simp

lemma scaled_unit_inner (ha : 0 < α) :
    Tendsto (fun n : ℕ => (log n - 1) * unitFraction (lawMod n α))
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant) / α)) := by
  have hz : Tendsto (fun n : ℕ => unitFraction (lawMod n α)) atTop (𝓝 0) := by
    have hv := (scaled_unit_limit ha).div_atTop logNatTop
    refine hv.congr' ?_
    filter_upwards [logNatTop.eventually (eventually_gt_atTop 0)] with n hn
    exact mul_div_cancel_left₀ _ hn.ne'
  have hx := (scaled_unit_limit ha).sub hz
  rw [sub_zero] at hx
  exact hx.congr (fun n => by ring)

theorem below_edge (ha : 0 < α) (hb : α < cutEdge) :
    ∀ᶠ n : ℕ in atTop, 2 < (log n - 1)*unitFraction (lawMod n α) := by
  have hh : 2 < exp (-Real.eulerMascheroniConstant)/α := by
    unfold cutEdge at hb
    rw [lt_div_iff₀ ha]
    linarith
  exact (scaled_unit_inner ha).eventually (lt_mem_nhds hh)

theorem above_edge (ha : cutEdge < α) :
    ∀ᶠ n : ℕ in atTop, log n * unitFraction (lawMod n α) < 2 := by
  have ht := cut_edge_quarter.trans ha
  have hp : 0 < α := by linarith
  have hh : exp (-Real.eulerMascheroniConstant)/α < 2 := by
    unfold cutEdge at ha
    rw [div_lt_iff₀ hp]
    linarith
  exact (scaled_unit_limit hp).eventually (gt_mem_nhds hh)

#print axioms fraction_pos
#print axioms law_pos
#print axioms fact_primes
#print axioms fact_fraction
#print axioms cut_edge_quarter
#print axioms scaled_unit_limit
#print axioms scaled_unit_inner
#print axioms below_edge
#print axioms above_edge

end ZwsAudit.PrimeMark
end
