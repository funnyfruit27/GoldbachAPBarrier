import ZwsCheckStripUnif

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

theorem row_translate (hX : 0 < X) (hd : 1 ≤ d) (hn : X ≤ n)
    (hz : 1 ≤ z) (he : beyond z d) (hs : Squarefree d) :
    |rowSum d (X/d) - (levelSum X - log d)| ≤
      (tau d ^ 2 / z) * envelope n + 10 * ((d:ℝ)/X)^(1/4:ℝ) * reserve := by
  refine (abs_sub_le _ (levelSum (X/d)) _).trans
    (add_le_add ((row_deviation hs _).trans ?_) (translate hX hd))
  exact mul_le_mul (rough_charge hz he)
    (level_upper (hX.trans_le hn) ((Nat.div_le_self X d).trans hn))
    (level_nn _) (by positivity)

def perDiv (Q p d : ℕ) := blend Q p (rowSum d (Q/d)) (rowSum d (8*Q/d))

lemma recover (hp : 1 ≤ p) (Q : ℕ) :
    profile Q p = ∑ d ∈ p.divisors, mob d * perDiv Q p d := by
  rw [profile,all_rows hp,all_rows hp,blend,← sum_sub_distrib,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun d _ => by unfold perDiv blend;ring

lemma reproduce (hQ : 1 ≤ Q) (d p : ℕ) :
    blend Q p (levelSum Q - log d) (levelSum (8*Q) - log d) = log p - log d := by
  have hg : 0 < gap Q := lt_of_lt_of_le (by norm_num) (gap_lower hQ)
  rw [blend,sub_sub_sub_cancel_right,← show gap Q = levelSum (8*Q)-levelSum Q from rfl,
    mul_div_cancel₀ _ hg.ne']
  ring

lemma div_blend (hn : 1 ≤ n) (hQ : 1 ≤ Q) (hx : Q ≤ n) (hp : p ≤ n)
    (h : ∀ X, Q ≤ X → X ≤ 8*Q → |rowSum d (X/d) - (levelSum X - log d)| ≤ δ) :
    |perDiv Q p d - (log p - log d)| ≤ 33*δ*envelope n := by
  have hw : Q ≤ 8*Q := by omega
  have h1 := h Q le_rfl hw
  have h2 := h (8*Q) hw le_rfl
  have h3 := blend_ratio hn hQ hx hp
  have h4 : |(rowSum d (8*Q/d) - rowSum d (Q/d)) -
      ((levelSum (8*Q)-log d)-(levelSum Q-log d))| ≤ δ+δ := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add h2 h1)
  rw [perDiv,← reproduce hQ d p,blend,blend,add_sub_add_comm,← sub_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hd := (abs_nonneg _).trans h1
  refine (add_le_add h1 (mul_le_mul h4 h3 (abs_nonneg _) (by positivity))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (env_one n) hd]

#print axioms recover
#print axioms div_blend

end ZwsAudit.Strip
end
