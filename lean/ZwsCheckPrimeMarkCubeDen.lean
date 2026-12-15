import ZwsCheckPrimeMarkWeighted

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

lemma atten_cube (ha : 0 ≤ α) (hb : α ≤ 1/2) :
    (1-(1-1/4)*α)^3 ≤ (1-α)^2 := by
  have hv : 0 ≤ 27*(α-1/2)^2 + 17*(1/2-α) + 3/4 := by
    have := sub_nonneg.mpr hb
    positivity
  linarith only [mul_nonneg ha hv]

lemma atten_nn (ev : Even n) (hp : ∀ p ∈ V, Nat.Prime p) :
    0 ≤ attenuate n (1/4) V := by
  refine prod_nonneg fun p h => ?_
  linarith only [(mass_bounds ev (hp p h)).2.1]

lemma cube_all (ev : Even n) (hp : ∀ p ∈ V, Nat.Prime p) :
    (attenuate n (1/4) V)^3 ≤ (Sieve.density (localMass n) V)^2 := by
  rw [attenuate,Sieve.density,← prod_pow,← prod_pow]
  refine Finset.prod_le_prod₀ (fun p h => pow_nonneg
    (by linarith only [(mass_bounds ev (hp p h)).2.1]) _) ?_
  intro p h
  exact atten_cube (mass_bounds ev (hp p h)).1 (mass_bounds ev (hp p h)).2.1

def upperPrimes (n i : ℕ) := head (cut n i)
def zone (n i v : ℕ) := upperPrimes n v \ upperPrimes n i
def faint (n i v : ℕ) := smoothDen n (1/4) (upperPrimes n i) (zone n i v)
def faintScale (n i v : ℕ) := log n * faint n i v

lemma mem_upper : p ∈ upperPrimes n i ↔ p ≤ cut n i ∧ Nat.Prime p := by
  rw [upperPrimes,head,Nat.floor_natCast,Nat.mem_primesLE]

lemma upper_sub (n : ℕ) (hv : v ≤ i) : upperPrimes n i ⊆ upperPrimes n v :=
  fun _ hp => mem_upper.mpr ⟨(mem_upper.mp hp).1.trans (cut_dec n hv),(mem_upper.mp hp).2⟩

lemma zone_primes (n i v : ℕ) : ∀ p ∈ zone n i v, Nat.Prime p :=
  fun _ h => (mem_upper.mp (mem_sdiff.mp h).1).2

lemma faint_nn (ev : Even n) (i v : ℕ) : 0 ≤ faint n i v :=
  mul_nonneg (localFactor_pos ev i).le (atten_nn ev (zone_primes n i v))

lemma local_merge (n : ℕ) (hv : v ≤ i) :
    Sieve.density (localMass n) (zone n i v) * localFactor n i = localFactor n v := by
  exact prod_sdiff (upper_sub n hv)

lemma faint_cube (ev : Even n) (hv : v ≤ i) :
    (faintScale n i v)^3 ≤ fullScale n i * fullScale n v ^ 2 := by
  change (log n * (localFactor n i * attenuate n (1/4) (zone n i v)))^3 ≤ _
  have h := cube_all ev (zone_primes n i v)
  have hp := localFactor_pos ev i
  have hl := log_nn n
  rw [fullScale,fullScale,← local_merge n hv]
  linarith only [mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ (log n)^3 * localFactor n i ^ 3)]

#print axioms atten_cube
#print axioms atten_nn
#print axioms cube_all
#print axioms mem_upper
#print axioms upper_sub
#print axioms zone_primes
#print axioms faint_nn
#print axioms local_merge
#print axioms faint_cube

end ZwsAudit.PrimeMark
end
