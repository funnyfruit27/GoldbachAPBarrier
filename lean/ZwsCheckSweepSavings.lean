import ZwsCheckSweepBound

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Sweep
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
open ZwsAudit.Strip
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket} {F : Finset (ℕ × ℕ)} {f u : ℕ → ℝ} {w : ℕ × ℕ → ℝ} {v : ℕ × ℕ}

def eta (k : ℕ) := 1/((2:ℝ)^k)

lemma price (hn : 4096 ≤ n) (hw : Piece n a b) (hB : 1 ≤ cut n k) :
    Tune.loss n (standard n) a b (eta k) + (n:ℝ)^(eta k) * standard n ≤
      8*(cut n k:ℝ)*(n:ℝ)^(3/4:ℝ) := by
  have h1 := simple_loss hn hw (eta k)
  have hg := standard_upper hn
  have h2 : (standard n:ℝ) ≤ (standard n:ℝ)^3 := by
    simpa using pow_le_pow_right₀ (by exact_mod_cast hg.2 : (1:ℝ) ≤ standard n)
      (by decide : (1:ℕ) ≤ 3)
  have h3 := mul_le_mul_of_nonneg_left (h2.trans (quarter_cube hn))
    (by positivity : 0 ≤ (n:ℝ)^eta k)
  have h4 : (n:ℝ)^eta k ≤ 2*(cut n k:ℝ) := by
    have ht : (1:ℝ) ≤ cut n k := by exact_mod_cast hB
    have hx := Nat.lt_floor_add_one ((n:ℝ)^eta k)
    rw [cut_as_power] at ht ⊢
    unfold eta at hx ⊢
    linarith
  have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (n:ℝ)^(3/4:ℝ))
  rw [Real.rpow_add (by positivity)] at h1
  linarith only [h1,h3,h5]

theorem payment (hn : 4096 ≤ n) (hw : Piece n a b) (hB : 1 ≤ cut n k)
    (hf : Allowed n i k F) :
    (F.card:ℝ) * ((cut n k:ℝ)^2 *
      (Tune.loss n (standard n) a b (eta k) + (n:ℝ)^eta k * standard n)) ≤
      8*(n:ℝ)/cut n k := by
  have h1 := (standard_scale hn).upper
  simp only [Nat.cast_one,sqrt_one,mul_one] at h1
  have hg : (F.card:ℝ)*(cut n k:ℝ)^4 ≤ fourth n :=
    le_trans (by exact_mod_cast hf.samples : (F.card:ℝ)*(cut n k:ℝ)^4 ≤ standard n) h1
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (price hn hw hB)
    (sq_nonneg _)) (Nat.cast_nonneg _)).trans ?_
  rw [le_div_iff₀ (by positivity)]
  have h2 := mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ (n:ℝ)^(3/4:ℝ))
  rw [← fourth_pow,show fourth n * fourth n ^ 3 = (n:ℝ) by
    rw [mul_comm,← pow_succ,fourth_four]] at h2
  rw [← fourth_pow]
  linarith only [h2]

#print axioms payment

end ZwsAudit.Sweep
end
