import ZwsCheckPrimeMarkRamWindow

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

lemma ram_fee_log (n : ℕ) : 4 * log n ^ 9 ≤ ramFee n := by
  have ht : n ≤ n*n := by cases n with
    | zero => exact le_rfl
    | succ m => exact Nat.le_mul_of_pos_right _ (by omega)
  have hh : log n ≤ ramEnv n :=
    (log_order ht).trans ((le_add_of_nonneg_left zero_le_one).trans (env_big _))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nn n) hh 9) (by norm_num)

lemma local_price (hc : logPrices n) (hd : d ∈ Icc 1 n) (p : ℕ) :
    |localWeight n d p| ≤ 2 * log n ^ 4 := by
  obtain ⟨ha,hb⟩ := hc d hd
  rw [localWeight]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg (invLog_nn _)]
  have h1 := mul_le_of_le_one_right (abs_nonneg (edgeB (standard n) d)) (invLog_le p)
  linarith only [ha,hb,h1]

def frozenSum (n p : ℕ) (V : Finset ℕ) (r : ℕ) :=
  ∑ d ∈ V, localWeight n d p * divides d r

lemma frozenSum_cap (hc : logPrices n) (hv : V ⊆ Icc 1 n) (hr : 0 < r) (p : ℕ) :
    |frozenSum n p V r| ≤ 2 * log n ^ 4 * τ r := by
  have hm : V.filter (fun i => i ∣ r) ⊆ r.divisors :=
    fun i hi => Nat.mem_divisors.mpr ⟨(mem_filter.mp hi).2,hr.ne'⟩
  rw [frozenSum,show (∑ i ∈ V, localWeight n i p * divides i r) =
      ∑ i ∈ V.filter (fun i => i ∣ r), localWeight n i p by simp [sum_filter,divides],
    mul_comm _ (τ r),Rougher.tau,← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
    (sum_le_sum_of_subset_of_nonneg hm (fun i _ _ => by positivity)))
  exact sum_le_sum fun i hi => local_price hc (hv (mem_filter.mp hi).1) p

lemma boundary_eval (hz : 1 ≤ tunedCut n) (D p r : ℕ) :
    (boundaryForm n D p).evalAt r =
      log p * frozenSum n p (Ioc D (8*standard n)) r *
        frozenSum n p (Icc 1 D) r * survivor (sweepDepth n) (tunedCut n) r := by
  have ht : survivor (sweepDepth n) (tunedCut n) r =
      stencil (gateCut n) (gateRule n) r := (binomial_apply hz le_rfl r).symm
  simp only [DivForm.evalAt,boundaryForm,ht,stencil,frozenSum,latticeBox,sum_product]
  conv_rhs => lhs; lhs; rw [mul_sum]
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun d _ => ?_
  conv_rhs => lhs; rw [mul_sum]
  rw [sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun e _ => by rw [lattice_dvd,latticeWeight]; ring

lemma RamWindow.parts (hw : RamWindow n D) :
    Ioc D (8*standard n) ⊆ Icc 1 n ∧ Icc 1 D ⊆ Icc 1 n := by
  have h1 := hw.dsmall
  have h2 := zone_bound hw.large
  exact ⟨fun _ h => mem_Icc.mpr (by have := mem_Ioc.mp h;omega),Icc_subset_Icc_right (by omega)⟩

#print axioms ram_fee_log
#print axioms local_price
#print axioms frozenSum_cap
#print axioms boundary_eval
#print axioms RamWindow.parts

end ZwsAudit.PrimeMark
end
