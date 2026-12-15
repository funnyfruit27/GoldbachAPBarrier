import ZwsCheckCrownMask

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Crown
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

def chosen (U : Finset ℕ) (n M K : ℕ) :=
  U.filter fun p => p.Coprime M ∧ (n-p).Coprime K

def roster (n i j a b M K : ℕ) := chosen (kept n i j a b) n M K

def flagged (n i j a b M K : ℕ) :=
  ∑ p ∈ roster n i j a b M K, modelValue n p

def adj (n i j a b M K : ℕ) := opportunity n a b + flagged n i j a b M K

lemma criterion (hw : Piece n a b) (hp : p ∈ kept n i j a b) (hy : 1 ≤ border n i)
    (hm : smoothAt (border n i) M) (hk : smoothAt (border n i) K) :
    gate M p * gate K (n-p) =
      1 + testAt (box (Twins.cut n i) (radius n i) (radius n i)) (multiplier M K) n p := by
  let z := Twins.cut n i
  let D := radius n i
  obtain ⟨ha,_⟩ := mem_filter.mp hp
  have hx := both_here ha
  have hu : node n i p := node_at hw hp false
  have ht : node n i (n-p) := node_at hw hp true
  have hD := radius_pos hy
  have hv : (1,1) ∈ words z D ×ˢ words z D :=
    mem_product.mpr ⟨words_one _ hD,words_one _ hD⟩
  let f := fun v => multiplier M K v * Sweep.flag n p v
  have hg : f (1,1) = 1 := by simp [f,multiplier,Sweep.flag,divides,inclusion]
  have he := add_sum_erase (words z D ×ˢ words z D) f hv
  rw [hg] at he
  refine Eq.trans ?_ he.symm
  rw [mask_slice hy hm hu hx.2.2.1,mask_slice hy hk ht hx.2.2.2,Finset.sum_product,sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun e _ => by unfold f Sweep.flag multiplier;dsimp;ring

#print axioms criterion

end ZwsAudit.Crown
end
