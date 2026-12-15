import ZwsCheckPrimeMarkMeasured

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

def tailSet (n i : ℕ) := (harvest n i).filter (fun p => depthAt i < peak n p)
def trash (n i : ℕ) := tailSet n i ∪
  (modest n i (start n) (stop n) \ refined n i (start n) (stop n))

theorem trash_weight :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, 6 ≤ i → ∀ᶠ n : ℕ in atTop, Even n →
      (trash n i).card * log n ^ 2 ≤ C * (capacityAt n / 2^i) := by
  obtain ⟨C,hC,h⟩ := peaked
  refine ⟨C+1,by positivity,?_⟩
  intro i hi
  filter_upwards [cut_ge_nat 6 65536,cut_ge_nat i 4,eventually_ge_atTop 4096,
    cut_large i 2 (2*2^i)] with n hy hz hn hl ev
  have hn' : 2 ≤ n := by omega
  have hh := capacity_nonneg hn' ev
  have ht : (tailSet n i).card * log n^2 ≤ C * (capacityAt n / 2^i) := by
    have he := h (l:=depthAt i) hn' ev (by omega : 4 ≤ i) hz (tailSet n i)
      (fun _ hp => (harvest_info hy hi (le_refl 6) (by omega) (mem_filter.mp hp).1).2.2.1)
      (fun _ hp => (mem_filter.mp hp).2.le)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (2:ℝ)^i)]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^((i+1)*6))
    have h1 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show (i+1)*6+i ≤ depthAt i by unfold depthAt;omega)
    rw [pow_add] at h1
    have hu := mul_le_mul_of_nonneg_right h1 (by positivity :
      0 ≤ ((tailSet n i).card:ℝ)*log n^2)
    linarith only [he,hu]
  let B := modest n i (start n) (stop n) \ refined n i (start n) (stop n)
  have hb : (B.card:ℝ) * log n^2 ≤ capacityAt n / 2^i := by
    refine (mul_le_mul_of_nonneg_right (count_dropped hn (by omega : 1 ≤ cut n i) (full n))
      (sq_nonneg _)).trans ?_
    have hx : 0 < (cut n i:ℝ) := by exact_mod_cast (by omega : 0 < cut n i)
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ hx (by positivity)]
    have hs : (n:ℝ) ≤ capacityAt n := le_mul_of_one_le_left (Nat.cast_nonneg n) (sigma_ge hn' ev)
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right hs hx.le]
  have hc : ((trash n i).card:ℝ) ≤ (tailSet n i).card + (B.card:ℝ) :=
    by exact_mod_cast (card_union_le (tailSet n i) B)
  linarith only [ht,hb,mul_le_mul_of_nonneg_right hc (sq_nonneg (log n))]

#print axioms trash_weight

end ZwsAudit.PrimeMark
end
