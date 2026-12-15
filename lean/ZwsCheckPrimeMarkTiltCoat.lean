import ZwsCheckPrimeMarkTiltSift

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

/-- A weight supported on zero or one hit in the band. -/
def oneCoat (n t : ℕ) (U : Finset ℕ) :=
  (1-(U.card:ℝ))*Sieve.density (Sieve.flag t) U +
    ∑ p ∈ U, (1-localMass n p)*Sieve.density (Sieve.flag t) (U.erase p)

lemma density_drop (f : ℕ → ℝ) (hp : p ∈ U) :
    (1-f p) * Sieve.density f (U.erase p) = Sieve.density f U :=
  Finset.mul_prod_erase U (fun q => 1-f q) hp

lemma coat_insert (n t : ℕ) (hp : p ∉ U) :
    oneCoat n t (insert p U) =
      (1-Sieve.flag t p)*oneCoat n t U +
      (Sieve.flag t p-localMass n p)*Sieve.density (Sieve.flag t) U := by
  have hE (q : ℕ) (hq : q ∈ U) :
      Sieve.density (Sieve.flag t) ((insert p U).erase q) =
        (1-Sieve.flag t p)*Sieve.density (Sieve.flag t) (U.erase q) := by
    have hn : q ≠ p := ne_of_mem_of_not_mem hq hp
    rw [erase_insert_of_ne hn.symm,Sieve.density,prod_insert (fun h => hp (mem_erase.mp h).2)]
    rfl
  have hD : Sieve.density (Sieve.flag t) (insert p U) =
      (1-Sieve.flag t p)*Sieve.density (Sieve.flag t) U :=
    prod_insert hp
  rw [oneCoat,oneCoat,hD,sum_insert hp,erase_insert hp,card_insert_of_notMem hp,
    Nat.cast_add,Nat.cast_one]
  have hv :
      (∑ q ∈ U, (1-localMass n q)*Sieve.density (Sieve.flag t) ((insert p U).erase q)) =
      (1-Sieve.flag t p)*(∑ q ∈ U, (1-localMass n q)*Sieve.density (Sieve.flag t) (U.erase q)) := by
    rw [mul_sum]
    exact sum_congr rfl fun q hq => by rw [hE q hq,mul_left_comm]
  rw [hv]
  ring

lemma coat_clear (n : ℕ) (hh : Sieve.survives U t) :
    oneCoat n t U = 1 - ∑ p ∈ U, localMass n p := by
  have hu (p) : Sieve.survives (U.erase p) t :=
    fun _ h => hh _ (mem_erase.mp h).2
  simp only [oneCoat,Sieve.mass_flag,hh,hu,ite_true,mul_one,sum_sub_distrib,sum_const,
    nsmul_eq_mul]
  ring

#print axioms density_drop
#print axioms coat_insert
#print axioms coat_clear

end ZwsAudit.PrimeMark
end
