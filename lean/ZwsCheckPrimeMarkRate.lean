import ZwsCheckPrimeMarkVariation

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

lemma minor_cost (k : ℕ) (i : ℕ) : ∀ᶠ n : ℕ in atTop, Even n →
    allowance n 1 ≤ Crown.unitRate i * capacityAt n ∧
    8*(n:ℝ)/Twins.cut n k ≤ Crown.unitRate i * capacityAt n := by
  have hu := Crown.rate_pos i
  filter_upwards [eventually_ge_atTop 2,
    logNatTop.eventually (eventually_ge_atTop (1/Crown.unitRate i)),
    cut_large k 0 (8/Crown.unitRate i)] with n hn hl hb ev
  rw [pow_zero,mul_one] at hb
  have hs : (n:ℝ) ≤ capacityAt n := le_mul_of_one_le_left (Nat.cast_nonneg _) (sigma_ge hn ev)
  have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hx := mul_le_mul_of_nonneg_left hs hu.le
  constructor
  · refine le_trans ?_ hx
    rw [allowance,pow_one,div_le_iff₀ (lt_of_lt_of_le (by positivity) hl)]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hu).mp hl) hn0]
  refine le_trans ?_ hx
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hb)]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hu).mp hb) hn0]

theorem rough_rate (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ k i : ℕ, 30 ≤ i → slots i * 2^k ≤ 2^i →
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
      ∀ F w, Allowed n i k F → disk F w →
        |signedTest F w n (refined n i a b)| ≤ C * Crown.unitRate i * capacityAt n := by
  obtain ⟨C,hC,h⟩ := expanded g
  refine ⟨2*C+2,by positivity,?_⟩
  intro k i hi hk
  filter_upwards [h k,minor_cost k i,cut_ge_nat i 4,repeated i (Crown.rate_pos i)]
    with n h1 h2 hz h3 ev a b hw F w hf hd
  have hh := h1 ev i (by omega) hk hz a b hw F w hf hd
  have ht := abs_sub_le (0:ℝ) (signedTest F w n (modest n i a b))
    (signedTest F w n (refined n i a b))
  simp only [zero_sub,abs_neg] at ht
  exact ht.trans ((add_le_add (hh.trans (add_le_add (h2 ev).2 le_rfl))
    (h3 ev a b hw hf hd)).trans_eq (by unfold Crown.unitRate;ring))

theorem wide_rate (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ k i : ℕ, 30 ≤ i → slots i * 2^k ≤ 2^i →
    ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
      distribution n i j k a b (C * Crown.unitRate i) := by
  obtain ⟨C,hC,h⟩ := rough_rate g
  refine ⟨C+2,by positivity,?_⟩
  intro k i hi hk
  have h4 : 4 ≤ i := by omega
  obtain ⟨s,_,h1⟩ := away h4 (Crown.rate_pos i)
  filter_upwards [eventually_ge_atTop s] with j hj
  filter_upwards [h k i hi hk,h1 j hj,typical_test h4 j (Crown.rate_pos i)] with n ha hb hc ev a b hw
  intro F w hf hd
  have hx := abs_sub_le (0:ℝ) (signedTest F w n (refined n i a b))
    (signedTest F w n (kept n i j a b))
  have hy := abs_sub_le (0:ℝ) (signedTest F w n (kept n i j a b))
    (testSum F w n (kept n i j a b) (modelValue n))
  simp only [zero_sub,abs_neg] at hx hy
  exact hy.trans ((add_le_add
    (hx.trans (add_le_add (ha ev a b hw F w hf hd) (hb ev a b hw hf hd)))
    (hc ev a b hf hd)).trans_eq (by ring))

#print axioms minor_cost
#print axioms rough_rate
#print axioms wide_rate

end ZwsAudit.PrimeMark
end
