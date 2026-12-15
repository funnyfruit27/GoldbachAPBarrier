import ZwsCheckTuneTiles

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Tune
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma fourth_pow (n : ℕ) : fourth n ^ 3 = (n:ℝ)^(3/4:ℝ) := by
  unfold fourth
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast _ 3,← Real.rpow_mul (by positivity)]
  norm_num

lemma scale_gain (hn : 1 ≤ n) (hh : 3 ≤ (n:ℝ)^(ε/2:ℝ)) (j : ℕ) :
    (n:ℝ)^(ε/2:ℝ) * (3 * (fourth n ^ 3 * √(j:ℝ))) ≤
    (n:ℝ)^(3/4+ε:ℝ) * √(j:ℝ) := by
  have hx : 0 < (n:ℝ) := by positivity
  rw [fourth_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity))
    (by positivity)).trans_eq ?_
  rw [Real.rpow_add hx]
  have hq : (n:ℝ)^ε = (n:ℝ)^(ε/2:ℝ) * (n:ℝ)^(ε/2:ℝ) := by
    rw [← Real.rpow_add hx,add_halves]
  rw [hq]
  ring

theorem many (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ j : ℕ, 1 ≤ j → (j:ℝ) ≤ √(n:ℝ) →
      ∀ F : Tiles, lawful n F → F.card ≤ j →
        deviation n (optimum n j) F ≤ (n:ℝ)^(3/4+ε:ℝ) * √(j:ℝ) := by
  have hh : 0 < ε/2 := by positivity
  filter_upwards [uniform g hh,logs_small 0 3 hh,eventually_ge_atTop 4096,
    logNatTop.eventually (eventually_ge_atTop 8)] with n hv hu hn hl ev j hj hk F hf hz
  have hr : RangeOK n j := ⟨hn,hj,hk⟩
  have hF : Windows.Layout n F := ⟨by omega,hl,hf⟩
  rw [pow_zero,mul_one] at hu
  exact (allocate hF hz (hv ev _ hr.ok)).trans
    ((hr.optimal _).trans (scale_gain (by omega) hu j))

def standard (n : ℕ) := optimum n 1

theorem individual (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
    |exactPairs n a b - signed n a b (standard n)| ≤ (n:ℝ)^(3/4+ε:ℝ) := by
  filter_upwards [many g he,eventually_ge_atTop 1] with n hv hn ev a b hw
  have hF : lawful n {(a,b)} := by
    constructor
    · intro w h
      obtain rfl := mem_singleton.mp h
      exact hw
    intro u hu v hv hne
    exact (hne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)).elim
  have hj : ((1:ℕ):ℝ) ≤ √(n:ℝ) := by
    rw [Nat.cast_one]
    exact (le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; exact hn)
  have hx := hv ev 1 le_rfl hj _ hF (by simp)
  simpa only [deviation,standard,sum_singleton,Nat.cast_one,sqrt_one,mul_one] using hx

#print axioms fourth_pow
#print axioms many
#print axioms individual

end ZwsAudit.Tune
end
