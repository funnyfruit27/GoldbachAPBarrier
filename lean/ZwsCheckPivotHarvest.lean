import ZwsCheckPivotBudget

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Pivot
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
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
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma harvest (f : ℕ → ℝ) (Q : ℕ) (c : Bool) (hU : U ⊆ stem h)
    (hs : ∀ p ∈ U, beyond z p ∧ beyond z (2*h-p)) :
    (∑ p ∈ U, poly f Q (corner c h p)^2) ≤ (quadraticSieve f Q h z c).siftedSum := by
  rw [BoundingSieve.siftedSum]
  change _ ≤ ∑ u ∈ (stem h).image (foot h),
    if Nat.Coprime (selbergPrimeProd z) u then onImage f Q h c u else 0
  rw [sum_image (foot_inj h)]
  let F := fun p => if Nat.Coprime (selbergPrimeProd z) (foot h p) then
    onImage f Q h c (foot h p) else 0
  have he (p : ℕ) : 0 ≤ F p := by
    unfold F
    split
    · exact onImage_nn ..
    exact le_rfl
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=F) hU (fun p _ _ => he p))
  refine sum_le_sum fun p hp => ?_
  have ha : Nat.Coprime (selbergPrimeProd z) (foot h p) :=
    ((avoiding (hs p hp).1).mul_left (avoiding (hs p hp).2)).symm
  unfold F
  rw [ite_eq_left ha,onImage_eq f Q c (hU hp)]

def halfFee (n Q z : ℕ) (b : Bool) :=
  8 * sigma n * n / log z ^ 2 * gcdForm (coefAt z b) Q + width n Q z b

theorem half_sieve (hh : 1 ≤ h) (hz : 4 ≤ z) (hq : Q ≤ 2*h)
    (hU : U ⊆ stem h) (hs : ∀ p ∈ U, beyond z p ∧ beyond z (2*h-p)) (b c : Bool) :
    (∑ p ∈ U, poly (coefAt z b) Q (corner c h p)^2) ≤ halfFee (2*h) Q z b := by
  have hz1 : (1:ℝ) < z := by exact_mod_cast (by omega : 1 < z)
  have hu : 0 < selbergG (goldbachSieve h z) z := selbergG_pos hz1.le
  have hl := Real.log_pos hz1
  have ht := (harvest (coefAt z b) Q c hU hs).trans (weighted_budget hq (by omega) b c h)
  refine ht.trans (add_le_add ?_ le_rfl)
  have hp := mul_le_mul_of_nonneg_left (height hh hz) (Nat.cast_nonneg h)
  have hx : (h:ℝ) / selbergG (goldbachSieve h z) z ≤
      8 * sigma (2*h) * ((2*h:ℕ):ℝ) / log z ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hp]
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hx (form_nonneg ..)

#print axioms harvest
#print axioms half_sieve

end ZwsAudit.Pivot
end
