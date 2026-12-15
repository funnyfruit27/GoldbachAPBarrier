import ZwsCheckRougherPay

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def allowance (n j : ℕ) : ℝ := n / log n ^ j

lemma standard_scale (hn : 4096 ≤ n) : RangeOK n 1 := by
  refine ⟨hn,le_rfl,?_⟩
  rw [Nat.cast_one,le_sqrt (by norm_num) (by positivity)]
  norm_num;omega

lemma loss_pay (j : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ a b, Piece n a b →
    Tune.loss n (standard n) a b (1/8) ≤ allowance n j := by
  filter_upwards [eventually_ge_atTop 4096,logs_small j 3 (by norm_num : (0:ℝ)<1/8)]
    with n hn hv a b hw
  have hs := standard_scale hn
  have hl : length a b ≤ n := by
    rw [length,Nat.card_Ioc]
    exact Nat.cast_le.mpr ((Nat.sub_le _ _).trans (hw.right.trans
      (by unfold stop;omega)))
  have h1 : Tune.loss n (standard n) a b (1/8) ≤ capacity n 1 (standard n) (1/8) := by
    rw [Tune.loss,capacity,Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right hl (by positivity))) (by positivity)
  have ho := h1.trans (hs.optimal _)
  have hn' : 0 < (n:ℝ) := by positivity
  have hp : 0 < log n := log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Nat.cast_one,sqrt_one,mul_one,fourth_pow] at ho
  refine ho.trans ?_
  rw [allowance,le_div_iff₀ (by positivity)]
  calc
    _ = (n:ℝ)^(1/8:ℝ) * (n:ℝ)^(3/4:ℝ) * (3 * log n ^ j) := by ring
    _ ≤ (n:ℝ)^(1/8:ℝ) * (n:ℝ)^(3/4:ℝ) * (n:ℝ)^(1/8:ℝ) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by rw [← Real.rpow_add hn',← Real.rpow_add hn'];norm_num

def useful (n j z : ℕ) : Prop :=
  1 ≤ z ∧ z ≤ n ∧
    ((44+4*j:ℕ):ℝ)*log (log n)*log z ≤ log (standard n) * log (log (log n))

lemma useful.choose (hn : 4096 ≤ n) (hl : 1 < log n) (h : useful n j z) :
    ∃ α, ScaleFits n z α ∧ slack n (standard n) j α := by
  have ht := (standard_scale hn).twice
  simp only [Nat.cast_one,sqrt_one,mul_one] at ht
  have hx : 1 < log n := hl
  have hq : 0 < log (standard n) := log_pos (by unfold standard;linarith only [ht,fourth_ge hn])
  let A := ((22+2*j:ℕ):ℝ) * log (log n)
  have ha : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (log_pos hx).le
  refine ⟨A / log (standard n),⟨h.1,h.2.1,div_nonneg ha hq.le,?_⟩,?_⟩
  · rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hq]
    have hv := h.2.2
    unfold A
    push_cast at hv ⊢
    linarith only [hv]
  rw [slack,mul_div_cancel₀ _ hq.ne']
#print axioms loss_pay
#print axioms useful.choose

end ZwsAudit.Rougher
end
