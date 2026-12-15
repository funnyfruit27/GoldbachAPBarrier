import ZwsCheckPrimeMarkJoinedLow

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

lemma lot_cap (hv : V ∈ firm n l j) :
    scaledLot n l j V * (cut n (primaryLevel l):ℝ)^quota l ≤ (n:ℝ)*log n^2 := by
  have hu : lot n l j V ⊆ bin n l j := by
    intro p hp
    exact (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  have hx := grouped_count (V:=V) (z:=rightCut n l) (k:=quota l) hu
    (fun p hp => (mem_filter.mp hp).2)
  have hc : V.card = quota l := (mem_filter.mp (mem_filter.mp hv).1).2
  rw [hc] at hx
  rw [scaledLot,mul_right_comm]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

lemma occupied_cap (n l j : ℕ) :
    firmMass n l j * (cut n (primaryLevel l):ℝ)^quota l ≤
      (firm n l j).card * (n * log n^2) := by
  rw [firmMass,overlapYield,sum_mul,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun V hv => lot_cap hv

theorem occupied_lower (g : Global) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      c * 2^primaryLevel l * sigma n * (cut n (primaryLevel l):ℝ)^quota l ≤
        (firm n l j).card * log n^2 := by
  obtain ⟨c,hc,h⟩ := overlap_lower g
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with l hl
  filter_upwards [hl] with j hj
  filter_upwards [hj,eventually_ge_atTop 1] with n hn ha ev
  have hh := (mul_le_mul_of_nonneg_right (hn ev)
    (by positivity : 0 ≤ (cut n (primaryLevel l):ℝ)^quota l)).trans (occupied_cap n l j)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < n by exact_mod_cast ha)
  unfold capacityAt at hh
  linarith only [hh]

#print axioms lot_cap
#print axioms occupied_cap
#print axioms occupied_lower

end ZwsAudit.PrimeMark
end
