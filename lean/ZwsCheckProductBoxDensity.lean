import ZwsCheckProductBoxSquares

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.ProductBox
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

lemma rich_mass (hy : 10 ≤ y)
    (h : ((sizeAt y:ℝ)/480)^2 ≤ ∑ i ∈ centres y, costAt y i) :
    (sizeAt y:ℝ) / 1000000000000 < ∑ i ∈ rich y, sigma (2*i) := by
  have hs : 0 < sizeAt y := lt_of_lt_of_le (by decide) (size_large hy)
  have hl : 0 < (sizeAt y:ℝ) := by positivity
  have hi := h.trans (sum_le_sum fun _ hi => cost_density hy hi)
  rw [sum_add_distrib,← sum_filter,← mul_sum,← mul_sum] at hi
  have hu : (centres y).filter (· ∈ rich y) = rich y := by
    ext i
    exact ⟨fun hh => (mem_filter.mp hh).2,fun hh =>
      mem_filter.mpr ⟨(mem_filter.mp hh).1,hh⟩⟩
  rw [hu] at hi
  refine lt_of_mul_lt_mul_left ?_ hl.le
  have hh := mul_le_mul_of_nonneg_left (sig_linear y) hl.le
  linarith only [hi,hh,sq_pos_of_pos hl]

theorem abundant :
    ∀ᶠ y : ℕ in atTop, (sizeAt y:ℝ) / 10^26 < (rich y).card := by
  filter_upwards [eventually_ge_atTop 10,all_pairs] with y hy ha
  have hh := rich_mass hy ha
  have hs : 0 < sizeAt y := lt_of_lt_of_le (by decide) (size_large hy)
  have hl : 0 < (sizeAt y:ℝ) := by positivity
  have hq := (pow_lt_pow_left₀ hh (by positivity) (by decide : (2:ℕ) ≠ 0)).trans_le
    (sig_rich_sq y)
  refine lt_of_mul_lt_mul_left ?_ hl.le
  linarith only [hq,sq_pos_of_pos hl]

theorem frequent_rich :
    ∃ᶠ n : ℕ in atTop, Even n ∧ ∃ y : ℕ, 10 ≤ y ∧ corridor y n ∧
      capacityAt n / 1000000000 ≤ (picked y n).card * log n ^ 2 := by
  rw [frequently_atTop]
  intro N
  obtain ⟨y,hy,h10,hN⟩ := (abundant.and ((eventually_ge_atTop 10).and
    (eventually_ge_atTop N))).exists
  have hs : 0 < sizeAt y := lt_of_lt_of_le (by decide) (size_large h10)
  have hu : 0 < (rich y).card := Nat.cast_pos.mp (lt_trans (by positivity) hy)
  obtain ⟨i,hi⟩ := card_pos.mp hu
  obtain ⟨hc,hp⟩ := mem_filter.mp hi
  have hf := corridor_at hc
  exact ⟨2*i,hN.trans ((Nat.le_self_pow (by decide : (64:ℕ) ≠ 0) y).trans
    (room_lower hf)),even_two_mul _,y,h10,hf,hp⟩

#print axioms rich_mass
#print axioms abundant
#print axioms frequent_rich

end ZwsAudit.ProductBox
end
