import ZwsCheckPrimeMarkClusterValue

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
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

theorem pickup_price (l : ℕ) (he : 0 < ε) :
    ∀ j : ℕ, 6 ≤ j → ∀ᶠ n : ℕ in atTop, Even n → ∀ u : ℕ, u ≤ 15*l →
      |pickup n l j u - retainedSum n (primaryLevel l) j (firstBand n (sideLevel l u))| ≤
        ε*capacityAt n := by
  intro j hj
  have hi : 4 ≤ primaryLevel l := by unfold primaryLevel;omega
  filter_upwards [cut_ge_nat 6 65536,cut_ge_nat j 1,eventually_ge_atTop 2,
    cut_ge_nat (primaryLevel l) 4,logNatTop.eventually (eventually_gt_atTop 0),
    logNatTop.eventually (eventually_ge_atTop (room (primaryLevel l)*(2*log 4)/ε))]
    with n hy hz hn hi' hL h0 ev u hu
  have hs := capacity_nonneg hn ev
  have hl : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hc := kept_price (a:=start n) (b:=stop n) (j:=j) hi hn ev hi'
  have ht := (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (cluster_sub n l j u))) (sq_nonneg (log n))).trans hc
  change |(∑ p ∈ cluster n l j u, modelValue n p) - ∑ p ∈ cluster n l j u, log p^2| ≤ _
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun p hp =>
    (point_model hy hj hz hu hp).2.2).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  apply le_of_mul_le_mul_right _ hL
  linarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2*log 4),
    mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp h0) hs]

theorem pickup_law (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ j : ℕ, 6 ≤ j → ∀ᶠ n : ℕ in atTop, Even n →
      ∀ u : ℕ, u ≤ 15*l →
        |pickup n l j u - firstConst*2^u*capacityAt n| ≤ ε*capacityAt n := by
  have hd : 0 < ε/2 := by positivity
  filter_upwards [fan_law g hd,eventually_ge_atTop 4] with l h1 hl
  intro j hj
  filter_upwards [pickup_price l hd j hj,h1 j hj,cut_ge_nat 6 65536,
    cut_ge_nat j 1,cut_ge_nat (secondLevel l) 4] with n ha hb hy hz hc ev u hu
  have ht := hb ev u hu
  rw [inside_value hl hu hj hy hz hc] at ht
  exact (abs_sub_le _ _ _).trans ((add_le_add (ha ev u hu) ht).trans_eq (by ring))

#print axioms pickup_price
#print axioms pickup_law

end ZwsAudit.PrimeMark
end
