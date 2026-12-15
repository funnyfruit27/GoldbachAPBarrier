import ZwsCheckSweepProject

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

theorem modest_test (g : Global) (k : ℕ) (he : 0 < ε) :
    ∃ t : ℕ, 20 ≤ t ∧ ∀ i : ℕ, t ≤ i → ∀ᶠ n : ℕ in atTop, Even n →
      ∀ a b, Piece n a b → ∀ F w, Allowed n i k F → disk F w →
      |signedTest F w n (modest n i a b)| ≤ ε * capacityAt n := by
  obtain ⟨C,_,h⟩ := raw g k
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (4*C/ε) (by norm_num : (1:ℝ) < 2)
  refine ⟨max t (2*k+20),by omega,?_⟩
  intro i hi
  filter_upwards [h,eventually_ge_atTop 2,cut_large k 0 (16/ε),cut_large i 0 4]
    with n h1 hn hx hz ev a b hw F w hf hd
  rw [pow_zero,mul_one] at hx hz
  have h2 := ht.le.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : t ≤ i))
  have h3 := capacity_nonneg hn ev
  have h4 : (n:ℝ) ≤ capacityAt n :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (sigma_ge hn ev)
  have ha : 8*(n:ℝ)/cut n k ≤ ε * capacityAt n / 2 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hx) (by norm_num)]
    linarith only [h4,mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hx) h3]
  have hb : 2*C * capacityAt n / (2:ℝ)^i ≤ ε * capacityAt n / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp h2) h3]
  exact (h1 ev i (by omega) (by exact_mod_cast hz) a b hw F w hf hd).trans (by linarith only [ha,hb])

#print axioms modest_test

end ZwsAudit.Sweep
end
