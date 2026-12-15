import ZwsCheckPrimeMarkNormLevel
import ZwsCheckPrimeMarkNormError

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

lemma raise_slope (ha : C*α < 1) : ∃ B : ℝ, C < B ∧ B*α < 1 := by
  by_cases h : 0 < α
  · obtain ⟨B,ht,hv⟩ := exists_between ((lt_div_iff₀ h).mpr ha)
    exact ⟨B,ht,(lt_div_iff₀ h).mp hv⟩
  exact ⟨C+1,by linarith,by linarith⟩

lemma norm_floor (hw : RamWindow n D) (p : ℕ) :
    1 ≤ levelSum (D*gateCut n) * squareNorm n D p := by
  have hf := selberg_minimum (Nat.mul_pos hw.dpos hw.gpos) (rough_within n D p)
  rwa [rough_unit hw,one_pow] at hf

theorem norm_lower (ha : α < 1/4) (hc : 0 < C) (hb : C*α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ D ∈ Icc 1 (powerAt n α), ∀ p : ℕ,
      3*n ≤ 8*p → C ≤ log p * squareNorm n D p := by
  filter_upwards [ram_window ha,level_compare hc hb,eventually_ge_atTop 1]
    with n hw ht hn D hd p hp
  have hf := norm_floor (hw D hd) p
  have hv := (ht D hd (hw D hd).gpos).trans (log_inner hn hp)
  have hu : 0 < squareNorm n D p :=
    pos_of_mul_pos_right (zero_lt_one.trans_le hf) (level_nn _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv hu.le)
  rw [mul_assoc]
  exact le_mul_of_one_le_right hc.le hf

theorem mean_negative (ha : α < 1/4) (hc : 0 < C) (hb : (C+1)*α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ D ∈ Icc 1 (powerAt n α), ∀ p ≤ n,
      3*n ≤ 8*p → meanAt n D p ≤ -C := by
  obtain ⟨B,ht,hu⟩ := raise_slope hb
  filter_upwards [norm_lower ha (show 0 < B by linarith) hu,
    mean_norm ha 0 (sub_pos.mpr ht),logNatTop.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 1] with n h1 h2 hl hn D hd p hp hh
  have hr := log_inner hn hh
  have h3 := (abs_le.mp (h2 D hd p hp (by linarith only [hl,hr]))).2
  rw [pow_zero,div_one] at h3
  linarith only [h1 D hd p hh,h3]

lemma zone_pair (hp : p ∈ centralZone n) :
    p ≤ n ∧ 3*n ≤ 8*p ∧ 3*n ≤ 8*(n-p) := by
  rw [centralZone,mem_Ioc,Coupled.start,Coupled.stop] at hp
  omega

theorem mean_product (ha : α < 1/4) (hc : 0 < C) (hb : (C+1)*α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      ∀ p ∈ centralZone n, C^2 ≤ meanAt n D p * meanAt n H (n-p) := by
  filter_upwards [mean_negative ha hc hb] with n ht D hd H hh p hp
  obtain ⟨hv,h1,h2⟩ := zone_pair hp
  have h3 := neg_le_neg (ht D hd p hv h1)
  have h4 := neg_le_neg (ht H hh (n-p) (Nat.sub_le ..) h2)
  rw [neg_neg] at h3 h4
  rw [sq,← neg_mul_neg (meanAt n D p)]
  exact mul_le_mul h3 h4 hc.le (hc.le.trans h3)

#print axioms raise_slope
#print axioms norm_floor
#print axioms norm_lower
#print axioms mean_negative
#print axioms zone_pair
#print axioms mean_product

end ZwsAudit.PrimeMark
end
