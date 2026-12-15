import ZwsCheckCrownMarks

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Crown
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

theorem variation_rate (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, 30 ≤ i →
    ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
      distribution n i j 5 a b (C * unitRate i) := by
  obtain ⟨C,hC,h⟩ := label_rate g
  refine ⟨C+2,by positivity,?_⟩
  intro i hi
  have h4 : 4 ≤ i := by omega
  obtain ⟨s,_,h1⟩ := away h4 (rate_pos i)
  filter_upwards [eventually_ge_atTop s] with j hj
  filter_upwards [h i hi,h1 j hj,typical_test h4 j (rate_pos i)] with n ha hb hc ev a b hw
  intro F w hf hd
  have hx := abs_sub_le (0:ℝ) (signedTest F w n (refined n i a b))
    (signedTest F w n (kept n i j a b))
  have hy := abs_sub_le (0:ℝ) (signedTest F w n (kept n i j a b))
    (testSum F w n (kept n i j a b) (modelValue n))
  simp only [zero_sub,abs_neg] at hx hy
  exact hy.trans ((add_le_add
    (hx.trans (add_le_add (ha ev a b hw F w hf hd) (hb ev a b hw hf hd)))
    (hc ev a b hf hd)).trans_eq (by ring))

#print axioms variation_rate

end ZwsAudit.Crown
end
