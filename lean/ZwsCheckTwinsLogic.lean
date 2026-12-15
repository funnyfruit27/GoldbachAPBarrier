import ZwsCheckTwinsNecessary

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def Remaining : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℕ, ∃ i : ℕ, t ≤ i ∧ ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
    δ * capacityAt n ≤ prediction n i (start n) (stop n)

def Lower : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
    δ * capacityAt n ≤ n * centralMass n

theorem strength (g : Global) : Remaining ↔ Lower := by
  constructor
  · rintro ⟨δ,hd,h⟩
    obtain ⟨t,_,ht⟩ := approximate g (by positivity : 0 < δ/2)
    obtain ⟨i,hi,hu⟩ := h t
    refine ⟨δ/2,by positivity,?_⟩
    filter_upwards [ht i hi,hu,eventually_ge_atTop 1] with n he ha hn ev hg
    have hh := (abs_le.mp (he ev _ _ (full n))).1
    rw [total_pair hn] at hh
    linarith only [hh,ha ev hg]
  rintro ⟨δ,hd,h⟩
  obtain ⟨t,_,ht⟩ := approximate g (by positivity : 0 < δ/2)
  refine ⟨δ/2,by positivity,?_⟩
  intro r
  refine ⟨max r t,le_max_left ..,?_⟩
  filter_upwards [ht _ (le_max_right r t),h,eventually_ge_atTop 1] with n he ha hn ev hg
  have hh := (abs_le.mp (he ev _ _ (full n))).2
  rw [total_pair hn] at hh
  linarith only [hh,ha ev hg]

lemma mass_decays (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → limitMass n < ε * capacityAt n := by
  filter_upwards [eventually_ge_atTop 2,logNatTop.eventually (eventually_ge_atTop 64),
    logNatTop.eventually (eventually_gt_atTop (mass/(32*ε)))] with n hn hl hh ev
  have hk : log n ≤ (ZwsAudit.k n:ℝ) := by
    rw [ZwsAudit.k,Nat.cast_max]
    apply le_max_of_le_right
    nlinarith only [Nat.lt_floor_add_one (log n ^ 2),hl]
  have hs := zero_lt_one.trans_le (sigma_ge hn ev)
  have hp : 0 < (ZwsAudit.k n:ℝ) := by linarith
  have hg := (div_lt_iff₀ (by positivity)).mp (hh.trans_le hk)
  rw [limitMass,capacityAt,ZwsAudit.threshold]
  field_simp
  linarith only [hg]

#print axioms strength
#print axioms mass_decays

end ZwsAudit.Twins
end
