import ZwsCheckPrimeMarkEnd
import ZwsCheckBoxLaw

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

/-- Independent prime hits. We retain the samples whose product, times a, fits under z. -/
def hitCDF (P : Finset ℕ) (w : ℕ → ℝ) (z a : ℕ) :=
  ∑ D ∈ P.powerset, if a*modulus D ≤ z then ZwsAudit.Box.law w P D else 0

def saneHit (P : Finset ℕ) (w : ℕ → ℝ) := ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1

variable {P : Finset ℕ} {f g : ℕ → ℝ}

lemma saneHit.mono (h : saneHit P f) (hu : U ⊆ P) : saneHit U f :=
  fun p hp => h p (hu hp)

lemma law_nonneg (h : saneHit P f) (D : Finset ℕ) : 0 ≤ ZwsAudit.Box.law f P D := by
  refine prod_nonneg fun p hp => ?_
  split
  · exact (h _ hp).1
  exact sub_nonneg.mpr (h _ hp).2

lemma hitCDF_mono (h : saneHit P f) (hab : a ≤ b) (z : ℕ) :
    hitCDF P f z b ≤ hitCDF P f z a := by
  apply sum_le_sum
  intro D _
  by_cases hv : b*modulus D ≤ z
  · rw [ite_eq_left hv,ite_eq_left ((Nat.mul_le_mul_right _ hab).trans hv)]
  rw [ite_eq_right hv]
  split
  · exact law_nonneg h D
  exact le_rfl

lemma hitCDF_base (f : ℕ → ℝ) (z a : ℕ) :
    hitCDF ∅ f z a = (if a ≤ z then 1 else 0) := by
  simp [hitCDF,modulus,ZwsAudit.Box.law]

lemma hitCDF_step (hp : p ∉ P) (f : ℕ → ℝ) (z a : ℕ) :
    hitCDF (insert p P) f z a =
      (1-f p)*hitCDF P f z a + f p*hitCDF P f z (a*p) := by
  unfold hitCDF
  rw [sum_powerset_insert hp, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun D hD => ?_
    have hu : p ∉ D := fun h => hp (mem_powerset.mp hD h)
    simp [ZwsAudit.Box.law,prod_insert hp,hu,mul_ite]
  refine sum_congr rfl fun D hD => ?_
  have hu : p ∉ D := fun h => hp (mem_powerset.mp hD h)
  have eq : (∏ q ∈ P, if q ∈ insert p D then f q else 1 - f q) =
      ∏ q ∈ P, if q ∈ D then f q else 1 - f q := by
    refine prod_congr rfl fun q hq => ?_
    have hn : q ≠ p := fun e => hp (e ▸ hq)
    simp [hn]
  rw [ZwsAudit.Box.law,prod_insert hp,ite_eq_left (mem_insert_self ..),eq,modulus,
    prod_insert hu,mul_assoc,mul_ite,mul_zero]
  rfl

#print axioms saneHit.mono
#print axioms law_nonneg
#print axioms hitCDF_mono
#print axioms hitCDF_base
#print axioms hitCDF_step

end ZwsAudit.PrimeMark
end
