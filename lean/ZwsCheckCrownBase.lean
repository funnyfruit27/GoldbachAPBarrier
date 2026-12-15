import ZwsCheckCrownRate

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

theorem base_rate (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, 30 ≤ i → ∀ᶠ n : ℕ in atTop,
    Even n → ∀ a b, Piece n a b →
      |exactPairs n a b - Twins.prediction n i a b| ≤ C * unitRate i * capacityAt n := by
  obtain ⟨A,hA,ha⟩ := both_rough g 1
  obtain ⟨B,hB,hb⟩ := controlled
  refine ⟨A+B+2,by positivity,?_⟩
  intro i hi
  filter_upwards [ha,minimal_cost i,cut_ge_nat i 4,eventually_ge_atTop 4096,
    logNatTop.eventually (eventually_ge_atTop 1),repeat_small i (rate_pos i)]
    with n h1 h2 hz hn hl h3 ev a b hw
  have hu := h1 ev i (by omega) a b hw
  rw [as_total hw] at hu
  have ht := peak_control (i:=i) hn hl ev hb (by omega) hz a b
  have hc := capacity_nonneg (by omega : 2 ≤ n) ev
  have hd : B * capacityAt n / (2:ℝ)^(i+1) ≤ B * capacityAt n / (2:ℝ)^i :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
  rw [Twins.prediction,← sub_sub]
  change |errorAt n a b - _| ≤ _
  refine (abs_sub_le _ (Twins.total n (clipped n i a b)) _).trans ?_
  refine le_trans (add_le_add (hu.trans (add_le_add (h2 ev).1 le_rfl))
    ((abs_sub_le ..).trans (add_le_add (ht.trans hd) (h3 ev a b hw)))) ?_
  exact le_of_eq (by unfold unitRate;ring)

#print axioms base_rate

end ZwsAudit.Crown
end
