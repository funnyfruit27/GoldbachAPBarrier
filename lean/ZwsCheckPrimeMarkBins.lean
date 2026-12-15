import ZwsCheckPrimeMarkReadRate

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

abbrev Signature := Finset ℕ × Finset ℕ
def silent : Signature := (∅,∅)
def labels (n l h k : ℕ) (U : Finset ℕ) : Finset Signature :=
  insert silent (U.image fun p => basket n l p h k)
def fiber (n l h k : ℕ) (U : Finset ℕ) (b : Signature) :=
  U.filter fun p => basket n l p h k = b
def loadAt (n l h k : ℕ) (U : Finset ℕ) (b : Signature) :=
  ∑ p ∈ fiber n l h k U b, modelValue n p
def allKeys (n l j h k : ℕ) := labels n l h k (bin n l j)
def totalBin (n l j : ℕ) := tally n (primaryLevel l) j (start n) (stop n)
def drift (n l j h k : ℕ) (b : Signature) :=
  loadAt n l h k (bin n l j) b - if b = silent then totalBin n l j else 0
def totalDrift (n l j h k : ℕ) :=
  ∑ b ∈ allKeys n l j h k, |drift n l j h k b|

lemma silent_mem (n l j h k : ℕ) : silent ∈ allKeys n l j h k := mem_insert_self ..

lemma enter_keys (hp : p ∈ bin n l j) (h k : ℕ) :
    basket n l p h k ∈ allKeys n l j h k :=
  mem_insert_of_mem (mem_image_of_mem _ hp)

lemma by_keys (f : ℕ → ℝ) (hu : U ⊆ bin n l j) (h k : ℕ) :
    ∑ b ∈ allKeys n l j h k, ∑ p ∈ fiber n l h k U b, f p =
      ∑ p ∈ U, f p := by
  unfold fiber
  exact sum_fiberwise_of_maps_to (fun _ hp => enter_keys (hu hp) h k) f

lemma read_by_keys (f : Reader) (n l j h k : ℕ) :
    (∑ b ∈ allKeys n l j h k, f b.1 b.2 * loadAt n l h k (bin n l j) b) =
      survey n l j h k f := by
  unfold survey
  rw [← by_keys _ (Subset.refl (bin n l j)) h k]
  refine sum_congr rfl fun b _ => ?_
  rw [loadAt,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [poll,(mem_filter.mp hp).2]

lemma drift_dual (f : Reader) (n l j h k : ℕ) :
    (∑ b ∈ allKeys n l j h k, f b.1 b.2 * drift n l j h k b) =
      survey n l j h k f - f ∅ ∅ * totalBin n l j := by
  simp only [drift,mul_sub,sum_sub_distrib,read_by_keys,mul_ite,mul_zero]
  rw [sum_ite_eq' _ silent]
  rw [ite_eq_left (silent_mem ..)]
  rfl

#print axioms silent_mem
#print axioms enter_keys
#print axioms by_keys
#print axioms read_by_keys
#print axioms drift_dual

end ZwsAudit.PrimeMark
end
