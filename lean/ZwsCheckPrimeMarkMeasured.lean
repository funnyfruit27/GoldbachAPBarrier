import ZwsCheckPrimeMarkAllowance
import ZwsCheckPrimeMarkLogs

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

theorem row_control (g : Global) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      ∀ r ∈ growers n,
        |(r:ℝ)*log n*rowTheory n i r - expectedAt n i| ≤ K * (capacityAt n / 2^i) := by
  obtain ⟨C,hC,hg⟩ := theta_row g
  obtain ⟨K,hK,h⟩ := scale_upper
  refine ⟨2*exp 32*K+2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 14,
    budget_tends.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi hi'
  filter_upwards [h i,cut_ge_nat 6 65536,cut_ge_nat i 2,cut_large 6 3 (2*(2^i*C)),
    cut_large 6 0 (4*K*2^(2*i)),eventually_ge_atTop 2,
    logNatTop.eventually (eventually_ge_atTop 1)] with n hf hy hz hl hd hn h0 ev r hr
  rw [pow_zero,mul_one] at hd
  obtain ⟨hp,ht,_,hu,hb⟩ := grower_scale (j:=6) hy le_rfl hr
  obtain ⟨ha,hab,hb',_⟩ := division_plot hp hb
  have hv := row_depth hi hz
  have hh := hv.trans_lt ht
  have hw := deep_sift hg hC.le h0 ev hp (hp.two_le.trans ha) hab hb'
    hz hh (hh.le.trans ha) hi'.le
  let A : ℝ := (Ioc (start n/r) (stop n/r)).card
  let f := fullScale n i
  have h1 := (row_width hp hb)
  have h2 := error_charge (i:=i) hC.le (by omega) hn ev hu hv hl
  have h3 := width_charge hn ev (by omega) hu (hf ev) hd
  have h4 := sieve_charge ev h1.2 (hf ev)
  rw [mul_div_assoc] at h4
  have hh1 : |(r:ℝ)*log n*rowTheory n i r - r*A*f| ≤
      2*Sieve.budget i*(r*A*f) + capacityAt n/2^i := by
    have he := mul_le_mul_of_nonneg_left hw (mul_nonneg (Nat.cast_nonneg r) (log_nn n))
    rw [← abs_of_nonneg (mul_nonneg (Nat.cast_nonneg r) (log_nn n)),← abs_mul,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg r) (log_nn n))] at he
    rw [mul_sub] at he
    rw [show r*A*f = r*log n*(A*localFactor n i) by unfold f fullScale;ring]
    refine he.trans ?_
    rw [mul_add]
    exact add_le_add (le_of_eq (by
      change (r:ℝ)*log n*(2*Sieve.budget i*(A*localFactor n i)) = _
      ring)) h2
  have hh2 : |r*A*f - expectedAt n i| ≤ capacityAt n/2^i := by
    rw [show r*A*f - expectedAt n i = (r*A - (n:ℝ)/4)*f by unfold f expectedAt;ring,
      abs_mul,abs_of_nonneg (show 0 ≤ f from mul_nonneg (log_nn n) (localFactor_pos ev i).le)]
    exact (mul_le_mul_of_nonneg_right h1.1
      (mul_nonneg (log_nn n) (localFactor_pos ev i).le)).trans h3
  refine (abs_sub_le _ _ _).trans ((add_le_add hh1 hh2).trans ?_)
  change 2*Sieve.budget i*(r*A*f) ≤ 2*exp 32*K*(capacityAt n / 2^i) at h4
  linarith only [h4]

#print axioms row_control

end ZwsAudit.PrimeMark
end
