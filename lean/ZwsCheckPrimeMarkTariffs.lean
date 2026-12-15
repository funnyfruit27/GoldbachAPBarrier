import ZwsCheckPrimeMarkCover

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

lemma exponent_ratio (l : ℕ) (a b c : ℝ) :
    (64:ℝ)^(4*l) * (a*2^(factorLevel l + primaryLevel l)*b*(c*2^(4*l+3))*
      (2^(factorLevel l+1)*5/2^(secondLevel l))) =
      (a*c*5*2^16/2^l) * 2^(primaryLevel l) * b := by
  have ht : (64:ℝ) = 2^6 := by norm_num
  rw [ht,← pow_mul]
  have hx : (2:ℝ)^(6*(4*l))*2^(factorLevel l + primaryLevel l) * 2^(4*l+3) *
      2^(factorLevel l+1)*2^l = 2^16 * 2^(primaryLevel l) * 2^(secondLevel l) := by
    simp only [← pow_add]
    congr 1
    unfold factorLevel secondLevel primaryLevel
    omega
  field_simp
  linear_combination a*b*c*hx

theorem covering_fee :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 4 ≤ l → ∀ᶠ n : ℕ in atTop, Even n →
    ∀ U : Finset ℕ, (∀ p ∈ U, Twins.both n (cut n (primaryLevel l)) p) →
    ∑ p ∈ U, bandCost n (primaryLevel l) (factorLevel l)
        (ceilingAt n (secondLevel l)) (4*l) p ≤
      (C/2^l) * 2^(primaryLevel l) * capacityAt n := by
  obtain ⟨C,hC,h⟩ := varying_cofactor
  obtain ⟨K,hK,hk⟩ := fee_scale
  refine ⟨C*K*5*2^16,by positivity,?_⟩
  intro l hl
  let i := primaryLevel l
  let v := factorLevel l
  let k := secondLevel l
  have hi : v ≤ i := by unfold v i factorLevel primaryLevel;omega
  have hv : 6 ≤ v := by unfold v factorLevel;omega
  have ht : 6 ≤ k := by unfold k secondLevel;omega
  filter_upwards [h i v hv hi,max_ridge ht v,cut_ge_nat i 4,eventually_ge_atTop 2]
    with n hs hm hz hn ev U hg
  have hc : 0 ≤ C * 2^(v+i) * capacityAt n :=
    mul_nonneg (by positivity) (capacity_nonneg hn ev)
  have hu : Ticket n (cut n i) (cut n v) (C * 2^(v+i) * capacityAt n) := hs ev
  have hw := bill_all hc hu hg hm
  have hh := hk (u:=4*l+3) hz (by unfold i primaryLevel;omega)
  have hn' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hc)
    (by positivity : 0 ≤ (2:ℝ)^(v+1)*5/2^k)
  unfold bandCost
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (hw.trans hn') (by positivity : 0 ≤ (64:ℝ)^(4*l))).trans_eq
    (exponent_ratio l C (capacityAt n) K)

#print axioms exponent_ratio
#print axioms covering_fee

end ZwsAudit.PrimeMark
end
