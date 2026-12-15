import ZwsCheckPrimeMarkKeySize
import ZwsCheckPrimeMarkLoose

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

def pickup (n l j u : ℕ) := ∑ p ∈ cluster n l j u, modelValue n p

lemma cluster_info (hy : 65536 ≤ cut n 6) (hj : 6 ≤ j) (hz : 1 ≤ cut n j)
    (hu : u ≤ 15*l) (hp : p ∈ cluster n l j u) :
    beyond (standard n) p ∧ beyond (cut n 6) p := by
  have ht := harvest_info hy (show 6 ≤ primaryLevel l by unfold primaryLevel; omega)
    hj hz (field_sub _ (first_sub n (side_ge hu)) (mem_inter.mp hp).1)
  exact ⟨ht.2.2.2.2.1,ht.2.2.2.1⟩

lemma cluster_model (hy : 65536 ≤ cut n 6) (hj : 6 ≤ j) (hz : 1 ≤ cut n j)
    (hu : u ≤ 15*l) (hp : p ∈ cluster n l j u) :
    modelValue n p = log p * log (n-p:ℕ) := by
  have hx : node n (primaryLevel l) p := node_at (full n) (cluster_sub n l j u hp) false
  have hh := (cluster_info hy hj hz hu hp).1
  rw [modelValue,full_plain hx.1 hh ((by omega : 1 ≤ cut n 6).trans
    (by rw [std_cut];exact cut_dec n (by decide : 2 ≤ 6))) le_rfl]

lemma point_model (hy : 65536 ≤ cut n 6) (hj : 6 ≤ j) (hz : 1 ≤ cut n j)
    (hu : u ≤ 15*l) (hp : p ∈ cluster n l j u) :
    0 ≤ modelValue n p ∧ modelValue n p ≤ log n ^ 2 ∧
      |modelValue n p - log p ^ 2| ≤ 2*log 4*log n := by
  have hx : node n (primaryLevel l) p := node_at (full n) (cluster_sub n l j u hp) false
  have hm : node n (primaryLevel l) (n-p) := node_at (full n) (cluster_sub n l j u hp) true
  rw [cluster_model hy hj hz hu hp,pow_two,pow_two]
  refine ⟨mul_nonneg (log_nn _) (log_nn _),mul_le_mul (log_order hx.2.1)
    (log_order hm.2.1) (log_nn _) (log_nn _),?_⟩
  rw [← mul_sub,abs_mul,abs_of_nonneg (log_nn _),mul_comm (log p)]
  have ht := abs_sub_le (log (n-p:ℕ)) (log n) (log p)
  rw [abs_sub_comm _ (log n)] at ht
  exact mul_le_mul (by linarith only [ht,hx.gap,hm.gap]) (log_order hx.2.1)
    (log_nn _) (mul_nonneg (by norm_num) (log_nonneg (by norm_num)))

#print axioms cluster_info
#print axioms cluster_model
#print axioms point_model

end ZwsAudit.PrimeMark
end
