import ZwsCheckProductBoxStrong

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

def Scarcity (d : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ᶠ i : ℕ in atTop, ∃ᶠ j : ℕ in atTop,
    ∀ᶠ n : ℕ in atTop, Even n → Sieve.LocalGRH n →
      (Crown.strong n i j).card * log n ^ 2 * Crown.stretch i ^ d < c * capacityAt n

theorem no_scarcity (g : Global) (d : ℕ) : ¬ Scarcity d := by
  intro h
  obtain ⟨i,hi,hi7⟩ := ((h (1/1000000000) (by norm_num)).and_eventually
    (eventually_ge_atTop 7)).exists
  obtain ⟨j,hj,hj7⟩ := (hi.and_eventually (eventually_ge_atTop 7)).exists
  obtain ⟨n,⟨ev,ht⟩,hn⟩ := (frequent_many.and_eventually hj).exists
  have hx : Sieve.LocalGRH n := by
    intro q hq _ χ _ s h1 h2 hz
    exact @g q hq χ s h1 h2 hz
  have h1 : 1 ≤ Crown.degree i := le_trans (by decide) (Crown.degree_pos i)
  have h2 : (1:ℝ) ≤ Crown.degree i := by exact_mod_cast h1
  have hh : (1:ℝ) ≤ Crown.stretch i := by unfold Crown.stretch;linarith
  have hb := ht i j hi7 hj7
  rw [div_eq_mul_inv,mul_comm] at hb
  have he := hn ev hx
  rw [one_div] at he
  exact he.not_ge (hb.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hh)))

theorem three_tests (g : Global) :
    ¬Abel.Scarce ∧ ¬Pivot.Scarce ∧ ¬Crown.Scarce :=
  ⟨no_scarcity g 2,no_scarcity g 3,no_scarcity g 5⟩

#print axioms no_scarcity
#print axioms three_tests

end ZwsAudit.ProductBox
end
