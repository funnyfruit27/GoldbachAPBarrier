import ZwsCheckStripJoint

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Strip
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def Scarce : Prop :=
  ∀ t : ℕ, ∃ i : ℕ, t ≤ i ∧ ∀ s : ℕ, ∃ j : ℕ, s ≤ j ∧
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
      ((possible n i j).card:ℝ) < portion i * capacityAt n / log n ^ 2

theorem via_count (g : Global) (h : Scarce) : Sieve.Original := by
  apply Sieve.goal_of_escape
  obtain ⟨t,_,ha⟩ := force g
  obtain ⟨i,hi,hb⟩ := h t
  obtain ⟨s,_,hc⟩ := ha i hi
  obtain ⟨j,hj,hd⟩ := hb s
  filter_upwards [hc j hj,hd] with n he hf ev hg
  by_contra! hm
  obtain ⟨h1,h2⟩ := he ev hm
  exact (hf ev hg).not_ge (h1.trans (Nat.cast_le.mpr (card_le_card h2)))

def Remaining : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℕ, ∃ i : ℕ, t ≤ i ∧ ∀ s : ℕ, ∃ j : ℕ, s ≤ j ∧
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
    δ * capacityAt n ≤ estimate n i j (start n) (stop n)

theorem strength (g : Global) : Remaining ↔ Twins.Lower := by
  constructor
  · rintro ⟨δ,hd,h⟩
    obtain ⟨t,_,ht⟩ := reduce g (by positivity : 0 < δ/2)
    obtain ⟨i,hi,hu⟩ := h t
    obtain ⟨s,_,hs⟩ := ht i hi
    obtain ⟨j,hj,hv⟩ := hu s
    refine ⟨δ/2,by positivity,?_⟩
    filter_upwards [hs j hj,hv,eventually_ge_atTop 1] with n he ha hn ev hg
    have hh := (abs_le.mp (he ev _ _ (full n))).1
    rw [total_pair hn] at hh
    linarith only [hh,ha ev hg]
  rintro ⟨δ,hd,h⟩
  obtain ⟨t,_,ht⟩ := reduce g (by positivity : 0 < δ/2)
  refine ⟨δ/2,by positivity,?_⟩
  intro r
  obtain ⟨s,_,hs⟩ := ht _ (le_max_right r t)
  refine ⟨max r t,le_max_left ..,?_⟩
  intro u
  refine ⟨max u s,le_max_left ..,?_⟩
  filter_upwards [hs _ (le_max_right u s),h,eventually_ge_atTop 1] with n he ha hn ev hg
  have hh := (abs_le.mp (he ev _ _ (full n))).2
  rw [total_pair hn] at hh
  linarith only [hh,ha ev hg]

#print axioms via_count
#print axioms strength

end ZwsAudit.Strip
end
