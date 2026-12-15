import ZwsCheckMarkedBox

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

lemma root_standard (hn : 4096 ≤ n) :
    ((Nat.sqrt (standard n)):ℝ) ≤ (n:ℝ)^(1/8:ℝ) := by
  have hs := (standard_scale hn).upper
  simp only [Nat.cast_one,sqrt_one,mul_one] at hs
  have hx : ((Nat.sqrt (standard n)):ℝ) ≤ √(standard n:ℝ) :=
    (le_sqrt (by positivity) (by positivity)).mpr
      (by exact_mod_cast (show Nat.sqrt (standard n)^2 ≤ standard n by rw [sq];exact Nat.sqrt_le _))
  refine (hx.trans (sqrt_le_sqrt hs)).trans_eq ?_
  unfold fourth
  rw [sqrt_eq_rpow,sqrt_eq_rpow,sqrt_eq_rpow,← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity)]
  norm_num

lemma quarter_cube (hn : 4096 ≤ n) :
    (standard n:ℝ)^3 ≤ (n:ℝ)^(3/4:ℝ) := by
  have hs := (standard_scale hn).upper
  simp only [Nat.cast_one,sqrt_one,mul_one] at hs
  rw [← fourth_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hs 3

lemma simple_loss (hn : 4096 ≤ n) (hw : Piece n a b) (ε : ℝ) :
    Tune.loss n (standard n) a b ε ≤ 3 * (n:ℝ)^(3/4+ε:ℝ) := by
  have hs := standard_scale hn
  have hl : Tune.length a b ≤ n := by
    rw [Tune.length,Nat.card_Ioc]
    exact Nat.cast_le.mpr ((Nat.sub_le _ _).trans (hw.right.trans (by unfold stop;omega)))
  have h1 : Tune.loss n (standard n) a b ε ≤ capacity n 1 (standard n) ε := by
    rw [Tune.loss,capacity,Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right hl (by positivity))) (by positivity)
  refine (h1.trans (hs.optimal _)).trans_eq ?_
  rw [Nat.cast_one,sqrt_one,mul_one,fourth_pow,Real.rpow_add (by positivity)]
  ring

lemma edge_total (hn : 4096 ≤ n) (hw : Piece n a b) (ε : ℝ) :
    charges n (standard n) (Tune.loss n (standard n) a b ε) ((n:ℝ)^ε * standard n) ≤
      10 * ((Nat.sqrt (standard n):ℝ)*envelope n ^ 2) * (n:ℝ)^(3/4+ε:ℝ) := by
  have hv : 1 ≤ (Nat.sqrt (standard n):ℝ) := by
    exact_mod_cast root_pos (show 1 ≤ standard n from (standard_scale hn).lower)
  have he := one_le_mul_of_one_le_of_one_le hv (show 1 ≤ envelope n ^ 2 from one_le_pow₀ (env_one n))
  have hp := simple_loss hn hw ε
  have hc : (standard n:ℝ)^2 * ((n:ℝ)^ε * standard n) ≤ (n:ℝ)^(3/4+ε:ℝ) := by
    rw [Real.rpow_add (by positivity)]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (quarter_cube hn) (by positivity : 0 ≤ (n:ℝ)^ε))
  have h1 := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (n:ℝ)^(3/4+ε:ℝ))
  have h2 := mul_le_mul_of_nonneg_left hp (zero_le_one.trans he)
  rw [charges]
  linarith only [hp,hc,h1,h2]

#print axioms root_standard
#print axioms simple_loss
#print axioms edge_total

end ZwsAudit.Marked
end
