import ZwsCheckStripCross

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Strip
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def unitRate (C : ℝ) (z R : ℕ) := (C + 2*log R) / log z

lemma unitRate_nn (hc : 0 ≤ C) (z R : ℕ) : 0 ≤ unitRate C z R :=
  div_nonneg (add_nonneg hc (mul_nonneg (by norm_num) (log_nn _))) (log_nn _)

theorem slice_price :
    ∃ C : ℝ, 0 < C ∧ ∀ {z x y R : ℕ}, 4 ≤ z → z ≤ x → 1 ≤ R → y ≤ 2*x*R^2 →
      ∑ q ∈ later x y, (q:ℝ)⁻¹ ≤ unitRate C z R := by
  obtain ⟨M,_,C,hC,_,h⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  have h0 (d : ℕ) (hd : 3 ≤ d) :
      |(∑ p ∈ Cap.primesTo d, (p:ℝ)⁻¹) - (log (log d)+M)| ≤ C/log d := by
    refine le_trans (le_of_eq ?_) (h d hd).2.1
    simp only [one_div,Cap.primesTo,Conjectures.Goldbach.Mertens1874ThreePrimeTheoremsAux.filter_eq]
  have hp : 0 < 2*C + log 2 := by have := Real.log_pos (by norm_num : (1:ℝ)<2);positivity
  refine ⟨2*C + log 2,hp,?_⟩
  intro z x y R hz hx hr hy
  by_cases hw : x ≤ y
  · have xx : 0 < x := by omega
    have yy : 0 < y := by omega
    have hs : Cap.primesTo x ⊆ Cap.primesTo y :=
      filter_subset_filter _ (Icc_subset_Icc le_rfl hw)
    have hl := log_pos (show (1:ℝ) < z by exact_mod_cast (by omega : 1 < z))
    have hlx := log_pos (show (1:ℝ) < x by exact_mod_cast (by omega : 1 < x))
    have hly := log_pos (show (1:ℝ) < y by exact_mod_cast (by omega : 1 < y))
    have ho := Real.log_le_log (by positivity : 0 < (x:ℝ)) (Nat.cast_le.mpr hw)
    have hxy := Real.log_le_log (by positivity : 0 < (y:ℝ))
      (show (y:ℝ) ≤ 2*x*R^2 by exact_mod_cast hy)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity),Nat.cast_ofNat] at hxy
    have hd : log (log y / log x) ≤ (log 2 + 2*log R) / log x := by
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [sub_le_iff_le_add,← div_self hlx.ne']
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hlx.le
    have hu := div_le_div_of_nonneg_left hC.le hlx ho
    rw [later,sum_sdiff_eq_sub hs]
    refine le_trans ?_ (div_le_div_of_nonneg_left
      (add_nonneg hp.le (mul_nonneg (by norm_num) (log_nn R))) hl
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr hx)))
    rw [Real.log_div hly.ne' hlx.ne'] at hd
    have hh : (2*C + log 2 + 2*log R)/log x =
        C/log x + C/log x + (log 2 + 2*log R)/log x := by ring
    rw [hh]
    linarith only [hd,hu,(abs_le.mp (h0 x (by omega))).1,(abs_le.mp (h0 y (by omega))).2]
  have h1 : later x y = ∅ := by
    refine eq_empty_of_forall_notMem fun q hq => ?_
    have hh := in_later.mp hq
    omega
  rw [h1,sum_empty]
  exact unitRate_nn hp.le _ _

#print axioms slice_price

end ZwsAudit.Strip
end
