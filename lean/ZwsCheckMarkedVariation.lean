import ZwsCheckMarkedSigns

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem from_signs (hM : 1 ≤ M) (hK : 1 ≤ K)
    (hh : ∀ f, admissible f → |errorAt n a b - valued n a b Q M K f| ≤ T) :
    jointVariation n a b Q M K ≤ T := by
  have h1 := hh _ (signs_valid (jointCell n a b Q M K) (C:=1) (by norm_num))
  have h2 := hh _ (signs_valid (jointCell n a b Q M K) (C:=-1) (by norm_num))
  rw [read_signs _ _ _ _ hM hK,errorAt] at h1 h2
  rw [jointVariation,common,← le_sub_iff_add_le,abs_le]
  exact ⟨by linarith only [(abs_le.mp h1).1],by linarith only [(abs_le.mp h2).2]⟩

theorem variation_both (g : Global) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n →
    ∀ U V : Finset ℕ, tiny (rangeLimit n j) U → tiny (rangeLimit n j) V →
    ∀ a b, Piece n a b →
    jointVariation n a b (standard n) (modulus U) (modulus V) ≤ 3 * allowance n j := by
  filter_upwards [double_test g j] with n hh ev U V hu hv a b hw
  exact from_signs (mod_pos hu.primes) (mod_pos hv.primes)
    (fun f hf => hh ev U V hu hv f hf a b hw)

def wheel (n j : ℕ) := modulus (Cap.primesTo (rangeLimit n j))

def bothValue (n j a b : ℕ) := common n a b (standard n) (wheel n j) (wheel n j)

theorem all_primes (g : Global) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
    |exactPairs n a b - bothValue n j a b| +
      nonemptyCost n a b (standard n) (wheel n j) (wheel n j) ≤ 3 * allowance n j := by
  filter_upwards [variation_both g j] with n hh ev
  have hu : tiny (rangeLimit n j) (Cap.primesTo (rangeLimit n j)) := fun _ h => h
  exact hh ev _ _ hu hu

lemma nonempty_nn (n a b Q M K : ℕ) : 0 ≤ nonemptyCost n a b Q M K :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem individual (g : Global) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
    |exactPairs n a b - bothValue n j a b| ≤ 3 * allowance n j := by
  filter_upwards [all_primes g j] with n hh ev a b hw
  exact (le_add_of_nonneg_right (nonempty_nn _ _ _ _ _ _)).trans (hh ev a b hw)

#print axioms from_signs
#print axioms variation_both
#print axioms all_primes
#print axioms individual

end ZwsAudit.Marked
end
