import ZwsCheckPrimeMarkLawForce
import ZwsCheckPrimeMarkLawTest
import ZwsCheckPrimeMarkLawCover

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

def gridPower := (1/4 + cutEdge) / 2

lemma gridPower_bounds : 1/4 < gridPower ∧ gridPower < cutEdge := by
  rw [gridPower]
  constructor <;> linarith only [cut_edge_quarter]

theorem grid_law :
    ∀ᶠ n : ℕ in atTop, Even n →
    (∀ d ∈ Icc 1 (8*standard n), d ∣ lawMod n gridPower) ∧
    (∀ D, ∀ z ∈ latticeBox n D, latticeMod z ∣ lawMod n gridPower) ∧
    ∀ p ∈ centralZone n, ∀ Z ∈ Set.Icc (0:ℝ) (sigma n),
      ∃ w : MarkLaw n (lawMod n gridPower) (log p) (log (n-p:ℕ)),
        w.jointMass = Z ∧ (Z = 0 → w.avoids) ∧
        ∀ f : ZMod (lawMod n gridPower) → Bool → Bool → ℝ, SingleTest f →
          (∀ x a b, f x a b ≤ primeMark (log p) a * primeMark (log (n-p:ℕ)) b) →
          w.avg f ≤ 0 := by
  obtain ⟨h1,h2⟩ := gridPower_bounds
  have ha : 0 < gridPower := by linarith
  filter_upwards [law_grid h1,law_interval ha h2,lower_window ha h2] with n h h' hc ev
  refine ⟨h.1,h.2,?_⟩
  intro p hp z hz
  obtain ⟨w,hw,hw'⟩ := h' ev p hp z hz
  exact ⟨w,hw,hw',fun _ hf hb => no_single_bound (hc p hp).1 (hc p hp).2 w hf hb⟩

theorem force_positive (ha : cutEdge < α) (hb : α < 2*cutEdge) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n → ∀ p ∈ centralZone n,
      Nonempty (MarkLaw n (lawMod n α) (log p) (log (n-p:ℕ))) ∧
      ∀ w : MarkLaw n (lawMod n α) (log p) (log (n-p:ℕ)), C * sigma n < w.jointMass := by
  obtain ⟨h1,h2⟩ := law_scale_bounds ha hb
  have hh := mul_pos (sub_pos.mpr h2) (zero_lt_one.trans h1)
  rw [sub_mul] at hh
  obtain ⟨C,hC,hD⟩ := exists_between hh
  exact ⟨C,hC,law_force ha hb hC hD⟩

#print axioms gridPower_bounds
#print axioms grid_law
#print axioms force_positive

end ZwsAudit.PrimeMark
end
