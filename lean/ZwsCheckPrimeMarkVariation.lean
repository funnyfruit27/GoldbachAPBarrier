import ZwsCheckPrimeMarkCost

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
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

variable {A : Basket} {F : Finset (ℕ × ℕ)} {f u : ℕ → ℝ} {w : ℕ × ℕ → ℝ} {v : ℕ × ℕ}

theorem expanded (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, Even n → ∀ i : ℕ, 20 ≤ i → slots i * 2^k ≤ 2^i → 4 ≤ cut n i →
      ∀ a b, Piece n a b → ∀ F w, Allowed n i k F → disk F w →
      |signedTest F w n (modest n i a b)| ≤
        8*(n:ℝ)/cut n k + 2*C * capacityAt n / (2:ℝ)^i := by
  obtain ⟨C,hC,hc⟩ := controlled
  refine ⟨C,hC,?_⟩
  intro k
  filter_upwards [ready_edges g (show 0 < eta k by unfold eta;positivity),
    eventually_ge_atTop 4096,logNatTop.eventually (eventually_ge_atTop 1),
    cut_large k 0 1] with n hh hn hl hB ev i hi hh1 hz a b hw F w hf hd
  rw [pow_zero,mul_one] at hB
  have h1 : 1 ≤ cut n k := by exact_mod_cast hB
  obtain ⟨A,hA⟩ := build hn hl ev hc hC.le (by omega : 4 ≤ i)
  have he := hh ev (standard n) (standard_scale hn).ok a b hw
  have h2 := (prime_cost (by omega : 1 ≤ n) hh1 hA hf hd he).trans (payment hn hw h1 hf)
  have h3 := fit_loss hA hw hf hd
  have hv := capacity_nonneg (by omega) ev
  have hx : 0 < (2:ℝ)^i := by positivity
  have h4 : |signedTest F w n (clipped n i a b) - signedTest F w n (modest n i a b)| ≤
      C * capacityAt n / (2:ℝ)^i := by
    exact (trim hn hl ev hc (by omega) hz hf hd a b).trans
        (div_le_div_of_nonneg_left (by positivity) hx (pow_le_pow_right₀ (by norm_num) (by omega)))
  have h5 : |signedTest F w n (modest n i a b)| ≤
      |roughTest F w n a b A| + |roughTest F w n a b A - signedTest F w n (clipped n i a b)| +
      |signedTest F w n (clipped n i a b) - signedTest F w n (modest n i a b)| := by
    have h6 := abs_sub_le (0:ℝ) (roughTest F w n a b A) (signedTest F w n (clipped n i a b))
    have h7 := abs_sub_le (0:ℝ) (signedTest F w n (clipped n i a b)) (signedTest F w n (modest n i a b))
    simp only [zero_sub,abs_neg] at h6 h7
    exact h7.trans (add_le_add h6 le_rfl)
  exact h5.trans ((add_le_add (add_le_add h2 h3) h4).trans_eq (by ring))

#print axioms expanded

end ZwsAudit.PrimeMark
end
