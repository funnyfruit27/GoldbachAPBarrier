import ZwsCheckPrimeMarkArea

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

def harvest (n i : ℕ) := (growers n).biUnion (fun r => crop n r (cut n i))

lemma crop_sum (hy : 65536 ≤ cut n 6) (i : ℕ) :
    (harvest n i).card = ∑ r ∈ growers n, (crop n r (cut n i)).card := by
  refine card_biUnion ?_
  intro r hr s hs hne
  obtain ⟨hp,_,_,_,h1⟩ := grower_scale (j:=6) hy le_rfl hr
  obtain ⟨ht,_,_,_,h2⟩ := grower_scale (j:=6) hy le_rfl hs
  exact disjoint_left.mpr fun p h h' => hne (crop_unique hp ht h1 h2 h h')

lemma exp_gain (hc : 0 < C) (T : ℝ) : ∀ᶠ i : ℕ in atTop, T ≤ C*2^i := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (T/C) (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop m] with i hi
  rw [mul_comm,← div_le_iff₀ hc]
  exact hm.le.trans (pow_le_pow_right₀ (by norm_num) hi)

theorem gather (g : Global) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      δ*2^i*capacityAt n ≤ (harvest n i).card * log n ^ 2 := by
  obtain ⟨C,hC,hg⟩ := theta_row g
  obtain ⟨c,hc,hd⟩ := rough_density
  refine ⟨c/(32*38),by positivity,?_⟩
  filter_upwards [exp_gain hc 32,eventually_ge_atTop 14] with i hc' hi
  filter_upwards [hd i,cut_ge_nat 6 65536,cut_ge_nat i 2,cut_large 6 3 (2*C),
    eventually_ge_atTop 2,logNatTop.eventually (eventually_ge_atTop 1),grower_harmonic]
    with n hf hy hz hl hn hu hm ev
  have hs := sum_le_sum (s:=growers n) fun r hr =>
    one_grower hg hC.le hy hi hz hn hu ev hl hc' (hf ev) hr
  rw [← mul_sum,← sum_mul,← mul_sum,← Nat.cast_sum,← crop_sum hy] at hs
  have hv := capacity_nonneg hn ev
  have he := (mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ c*2^i*capacityAt n)).trans hs
  linarith only [he]

#print axioms crop_sum
#print axioms exp_gain
#print axioms gather

end ZwsAudit.PrimeMark
end
