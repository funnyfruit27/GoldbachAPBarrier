import ZwsCheckPrimeMarkGuardProduct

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

def guardBit (w b : ℝ) := (w-b)/(1-w)
def guardMode (n : ℕ) (D : Finset ℕ) (k : ℕ) :=
  ∏ p ∈ D, guardBit (localMass n p) (Sieve.flag k p)

lemma guardBit_one (h : C < 1) : guardBit C 1 = -1 :=
  (div_eq_iff (sub_pos.mpr h).ne').mpr (by ring)

lemma guardBit_zeroMean (h : C < 1) :
    C*guardBit C 1 + (1-C)*guardBit C 0 = 0 := by
  rw [guardBit_one h,guardBit,sub_zero,mul_div_cancel₀ _ (sub_pos.mpr h).ne']
  ring

lemma guardBit_variance (h : C < 1) :
    C*(guardBit C 1 * guardBit C 1) + (1-C)*(guardBit C 0 * guardBit C 0) = C/(1-C) := by
  rw [guardBit_one h,← mul_assoc (1-C),guardBit,sub_zero,mul_div_cancel₀ _ (sub_pos.mpr h).ne']
  have hn := sub_pos.mpr h
  field_simp
  ring

lemma guardMode_project [NeZero M] [NeZero d] (hd : d ∣ M) (hc : ∀ q ∈ U, q ∣ d)
    (n : ℕ) (x : ZMod M) :
    guardMode n U ((n:ZMod M)-x).val =
      guardMode n U ((n:ZMod d)-ZMod.castHom hd (ZMod d) x).val := by
  refine prod_congr rfl fun p hp => ?_
  rw [flag_residue ((hc p hp).trans hd),flag_residue (hc p hp),cast_reduce]

lemma guardMode_unit [NeZero M] (h : U ⊆ M.primeFactors) {x : ZMod M} (hx : IsUnit x)
    (n : ℕ) : guardMode n U x.val = guardOdds (localMass n) U := by
  have hs := (isUnit_survival x).1 hx
  refine prod_congr rfl fun p hp => ?_
  rw [guardBit,Sieve.flag,ite_eq_right (hs p (h hp)),sub_zero]

def pairBit (n : ℕ) (U V : Finset ℕ) (p : ℕ) (b : ℝ) :=
  (if p ∈ U then guardBit (localMass n p) b else 1) *
    (if p ∈ V then guardBit (localMass n p) b else 1)

lemma product_bit (n k : ℕ) (U V : Finset ℕ) :
    guardMode n U k * guardMode n V k =
      ∏ p ∈ U ∪ V, pairBit n U V p (Sieve.flag k p) := by
  unfold pairBit
  rw [prod_mul_distrib,← prod_filter,← prod_filter,
    show (U ∪ V).filter (fun p => p ∈ U) = U by ext;simp,
    show (U ∪ V).filter (fun p => p ∈ V) = V by ext;simp]
  rfl

#print axioms guardBit_one
#print axioms guardBit_zeroMean
#print axioms guardBit_variance
#print axioms guardMode_project
#print axioms guardMode_unit
#print axioms product_bit

end ZwsAudit.PrimeMark
end
