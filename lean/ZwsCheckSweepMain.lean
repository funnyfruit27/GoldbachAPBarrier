import ZwsCheckSweepEnergy

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Sweep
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket} {F : Finset (ℕ × ℕ)} {f u : ℕ → ℝ} {w : ℕ × ℕ → ℝ} {v : ℕ × ℕ}

def Remaining : Prop :=
  ∃ k : ℕ, 5 ≤ k ∧ ∃ δ : ℝ, 0 < δ ∧
  ∀ t : ℕ, ∃ i : ℕ, t ≤ i ∧ ∀ s : ℕ, ∃ j : ℕ, s ≤ j ∧
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
      ∃ D : ℕ, rangeAt n k D ∧ ∃ c : Bool,
        δ * capacityAt n ≤ secondEstimate n i j (start n) (stop n) D c

theorem strength (g : Global) : Remaining ↔ Twins.Lower := by
  constructor
  · rintro ⟨k,_,δ,hd,h⟩
    obtain ⟨t,_,ht⟩ := both_tests g k (by positivity : 0 < δ/2)
    obtain ⟨i,hi,hu⟩ := h t
    obtain ⟨s,_,hs⟩ := ht i hi
    obtain ⟨j,hj,hv⟩ := hu s
    refine ⟨δ/2,by positivity,?_⟩
    filter_upwards [hs j hj,hv,eventually_ge_atTop 1] with n he ha hn ev hg
    obtain ⟨D,hD,c,hc⟩ := ha ev hg
    have hh := (abs_le.mp (he ev _ _ (full n) D hD c)).1
    rw [total_pair hn] at hh
    linarith only [hh,hc]
  rintro ⟨δ,hd,h⟩
  obtain ⟨t,_,ht⟩ := both_tests g 5 (by positivity : 0 < δ/2)
  refine ⟨5,le_rfl,δ/2,by positivity,?_⟩
  intro r
  obtain ⟨s,_,hs⟩ := ht _ (le_max_right r t)
  refine ⟨max r t,le_max_left ..,?_⟩
  intro u
  refine ⟨max u s,le_max_left ..,?_⟩
  filter_upwards [hs _ (le_max_right u s),h,eventually_ge_atTop 1,cut_large 5 0 1]
    with n he ha hn hb ev hg
  rw [pow_zero,mul_one] at hb
  have hr := wide_ok (by decide : 4 ≤ 5) (by exact_mod_cast hb : 1 ≤ cut n 5)
  refine ⟨_,hr,false,?_⟩
  have hh := (abs_le.mp (he ev _ _ (full n) _ hr false)).2
  rw [total_pair hn] at hh
  linarith only [hh,ha ev hg]

theorem escape (g : Global) (h : Remaining) :
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n → ZwsAudit.threshold n < centralMass n := by
  obtain ⟨δ,hd,he⟩ := (strength g).mp h
  filter_upwards [he,mass_decays hd] with n hh ht ev hg
  have hx := (ht ev).trans_le (hh ev hg)
  exact lt_of_mul_lt_mul_left hx (Nat.cast_nonneg n)

theorem bridge (g : Global) (h : Remaining) : Sieve.Original :=
  Sieve.goal_of_escape (escape g h)

#print axioms strength
#print axioms escape
#print axioms bridge

end ZwsAudit.Sweep
end
