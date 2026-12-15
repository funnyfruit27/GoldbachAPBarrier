import ZwsCheckCrownSimplified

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

theorem label_rate (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, 30 ≤ i →
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
      ∀ F w, Allowed n i 5 F → disk F w →
        |signedTest F w n (refined n i a b)| ≤ C * unitRate i * capacityAt n := by
  obtain ⟨C,hC,h⟩ := Sweep.raw g 5
  refine ⟨2*C+2,by positivity,?_⟩
  intro i hi
  filter_upwards [h,minimal_cost i,cut_ge_nat i 4,repeated i (rate_pos i)]
    with n h1 h2 hz h3 ev a b hw F w hf hd
  have hh := h1 ev i hi hz a b hw F w hf hd
  have ht := abs_sub_le (0:ℝ) (signedTest F w n (modest n i a b))
    (signedTest F w n (refined n i a b))
  simp only [zero_sub,abs_neg] at ht
  exact ht.trans ((add_le_add (hh.trans (add_le_add (h2 ev).2 le_rfl))
    (h3 ev a b hw hf hd)).trans_eq (by unfold unitRate;ring))

#print axioms label_rate

end ZwsAudit.Crown
end
