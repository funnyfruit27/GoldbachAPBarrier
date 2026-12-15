import ZwsCheckProductBoxDensity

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

def signature (y n p : ℕ) : Prop :=
  p ∈ pool y ∧ plain (standard n) p < -(log n/2) ∧
  (∀ D : ℕ, 1 ≤ D → D ≤ y → plain D p = log p) ∧
  ∀ i j : ℕ, 7 ≤ i → 7 ≤ j → p ∈ Crown.strong n i j

lemma opposite (hy : 10 ≤ y) (hp : p ∈ picked y n) : n-p ∈ picked y n := by
  obtain ⟨ha,hb,hc,_⟩ := pair_info hy hp
  exact mem_filter.mpr ⟨hb,by rwa [Nat.sub_sub_self hc.2.1.le]⟩

lemma signature_at (hy : 10 ≤ y) (hp : p ∈ picked y n) : signature y n p := by
  obtain ⟨ha,_,hc,hd,_⟩ := pair_info hy hp
  exact ⟨ha,deep hy hd ha,fun _ ht hv => Crown.lower_only hc.1 hc.2.2.1 ht hv,
    fun _ _ hi hj => is_strong hy hi hj hp⟩

theorem region :
    ∀ᶠ y : ℕ in atTop, ∃ U : Finset ℕ, (sizeAt y:ℝ) / 10^26 < U.card ∧
      ∀ h ∈ U, corridor y (2*h) ∧
        capacityAt (2*h) / 1000000000 ≤ (picked y (2*h)).card * log (2*h:ℕ)^2 ∧
        ∀ p ∈ picked y (2*h), signature y (2*h) p ∧ signature y (2*h) (2*h-p) := by
  filter_upwards [abundant,eventually_ge_atTop 10] with y h1 hy
  refine ⟨rich y,h1,?_⟩
  intro h hh
  obtain ⟨hc,ht⟩ := mem_filter.mp hh
  exact ⟨corridor_at hc,ht,fun p hp =>
    ⟨signature_at hy hp,signature_at hy (opposite hy hp)⟩⟩

theorem frequent_many :
    ∃ᶠ n : ℕ in atTop, Even n ∧ ∀ i j : ℕ, 7 ≤ i → 7 ≤ j →
      capacityAt n / 1000000000 ≤ (Crown.strong n i j).card * log n ^ 2 := by
  refine frequent_rich.mono ?_
  rintro n ⟨ev,y,hy,_,h⟩
  exact ⟨ev,fun _ _ hi hj => h.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (is_strong hy hi hj))) (sq_nonneg _))⟩

#print axioms signature_at
#print axioms region
#print axioms frequent_many

end ZwsAudit.ProductBox
end
