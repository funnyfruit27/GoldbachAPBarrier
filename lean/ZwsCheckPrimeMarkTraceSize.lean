import ZwsCheckPrimeMarkTraceScale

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

lemma BalancedCut.small (h : BalancedCut n D) :
    (D:ℝ) ≤ √(n:ℝ) ∧ D ≤ Coupled.start n := by
  have hl := rootLog_one (by linarith only [h.frame.high] : 1 ≤ log n)
  have hh : (D:ℝ) ≤ √(n:ℝ) := (le_mul_of_one_le_right (Nat.cast_nonneg D)
    (one_le_pow₀ hl)).trans h.high
  exact ⟨hh,Nat.cast_le.mp (hh.trans h.frame.root)⟩

lemma BalancedCut.save (h : BalancedCut n D) : traceLoss n D ≤ 34*balanceScale n := by
  have hp := rootLog_one (by linarith only [h.frame.high] : 1 ≤ log n)
  have hd := h.pos
  have hu := h.small.1.trans
    (le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_pow₀ hp (n:=3)))
  have hb : (n:ℝ)/D ≤ 2*balanceScale n := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<D),balanceScale]
    have hh := mul_le_mul_of_nonneg_left h.low (Real.sqrt_nonneg (n:ℝ))
    rwa [Real.mul_self_sqrt (by positivity),show √(n:ℝ)*(2*D*rootLog n^3) =
      2*(√(n:ℝ)*rootLog n^3)*D by ring] at hh
  unfold traceLoss
  unfold balanceScale at *
  linarith only [hu,hb]

lemma BalancedCut.cross_scale (h : BalancedCut n D) :
    (D:ℝ) * apErr n ≤ (n:ℝ)*rootLog n := by
  have he : 1 ≤ log n := by linarith only [h.frame.high]
  have ht := mul_le_mul_of_nonneg_right h.high
    (mul_nonneg (Real.sqrt_nonneg (n:ℝ)) (zero_le_one.trans (rootLog_one he)))
  rw [← scale_err he,balanceScale]
  calc
    _ = ((D:ℝ)*rootLog n^3)*(√(n:ℝ)*rootLog n) := by ring
    _ ≤ _ := ht.trans_eq (by rw [←mul_assoc,Real.mul_self_sqrt (by positivity)])

lemma BalancedCut.level (h : BalancedCut n D) (hx : 4*(levelPrice+1) ≤ log n) :
    levelSum D ≤ log n-1-log n/4 := by
  have hp := h.pos
  have hl := Real.log_le_log (by positivity : (0:ℝ)<D) h.small.1
  rw [Real.log_sqrt (by positivity)] at hl
  linarith only [level_at hp,hx,hl]

lemma theta_budget (C : ℝ) : ∀ᶠ n : ℕ in atTop, C*apErr n ≤ (n:ℝ)/20 := by
  filter_upwards [logs_small 2 (20*C) (by norm_num : (0:ℝ) < 1/2)] with n hn
  rw [←Real.sqrt_eq_rpow] at hn
  have hh := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg (n:ℝ))
  rw [Real.mul_self_sqrt (by positivity)] at hh
  unfold apErr
  linarith only [hh]

#print axioms BalancedCut.small
#print axioms BalancedCut.save
#print axioms BalancedCut.cross_scale
#print axioms BalancedCut.level
#print axioms theta_budget

end ZwsAudit.PrimeMark
end
