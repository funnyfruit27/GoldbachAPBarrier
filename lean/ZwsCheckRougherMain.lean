import ZwsCheckRougherCriterion

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def splitCut (n j : ℕ) := cutoff n (2*j+29)
def modulusAt (n j : ℕ) := modulus (Cap.primesTo (splitCut n j))

theorem groups (g : Global) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
    variation n a b (standard n) (modulusAt n j) ≤ 2 * allowance n j := by
  filter_upwards [total_variation g j,eventually_ge_atTop 4096,
    (Real.tendsto_log_atTop.comp logNatTop).eventually (eventually_ge_atTop 1)]
    with n h hn hl ev
  exact h ev _ (allowed hn hl _) (Cap.primesTo (splitCut n j)) (fun _ h => h)

lemma precise (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → 2 * allowance n 3 ≤ ε * limitMass n := by
  have hx := Sieve.positive_mass
  filter_upwards [eventually_ge_atTop 2,logNatTop.eventually (eventually_ge_atTop 1),
    logNatTop.eventually (eventually_ge_atTop (64/(ε*mass)))] with n hn hl hu ev
  have hp : 0 < log n := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Quint.lower hn hl ev) he.le)
  have h1 := (div_le_iff₀ (by positivity : 0 < ε*mass)).mp hu
  rw [allowance]
  field_simp
  linarith only [h1]

theorem forced (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
    ∀ a b, Piece n a b →
    |opportunity n a b + groupValue n a b (standard n) (modulusAt n 3) 1| +
      others n a b (standard n) (modulusAt n 3) ≤ (1+ε)*limitMass n := by
  filter_upwards [groups g 3,precise he,eventually_ge_atTop 1] with n h hp hn ev hm a b hw
  have h1 := (h ev _ _ hw).trans (hp ev)
  have h2 : exactPairs n a b ≤ limitMass n :=
    (one_piece hn hw).trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have h3 := Windows.pair_nonnegative n a b
  rw [variation,errorAt] at h1
  rw [add_mul,one_mul,← le_sub_iff_add_le,abs_le]
  have h4 := abs_le.mp (le_sub_iff_add_le.mpr h1)
  exact ⟨by linarith only [h4.2,h2,h3],by linarith only [h4.1,h2]⟩

theorem escape (g : Global) (h : Remaining) :
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n → ZwsAudit.threshold n < centralMass n :=
  Tune.escape g (to_power g h)

theorem bridge (g : Global) (h : Remaining) : Sieve.Original :=
  Sieve.goal_of_escape (escape g h)

#print axioms groups
#print axioms precise
#print axioms forced
#print axioms escape
#print axioms bridge

end ZwsAudit.Rougher
end
