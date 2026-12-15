import ZwsCheckPrimeMarkMovingAbel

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

variable {F : Finset (ℕ × ℕ)} {l r : Bool}

def atomicSet (l : Bool) (p : ℕ) : Finset ℕ := if l then p.primeFactors else {1}
def atomicLog (l : Bool) (p : ℕ) : ℝ := if l then log p else 1
def atomicTag (l : Bool) (p : ℕ) := if l then Nat.Prime p else p = 1
def logPair (l r : Bool) (v : ℕ × ℕ) := atomicLog l v.1 * atomicLog r v.2

def atomWeight (l r : Bool) (F : Finset (ℕ × ℕ)) (v : ℕ × ℕ) :=
  if v ∈ F ∧ atomicTag l v.1 ∧ atomicTag r v.2 then logPair l r v else 0

def atomicSum (l r : Bool) (F : Finset (ℕ × ℕ)) (n p : ℕ) :=
  ∑ v ∈ ((atomicSet l p ×ˢ atomicSet r (n-p)) ∩ F), logPair l r v

lemma tag_iff (hp : 0 < p) :
    q ∈ atomicSet l p ↔ atomicTag l q ∧ q ∣ p := by
  cases l
  · simp [atomicSet,atomicTag]
    intro h; rw [h]; exact one_dvd _
  · simp [atomicSet,atomicTag,Nat.mem_primeFactors,hp.ne']

lemma atomic_total (hs : Squarefree p) :
    ∑ q ∈ atomicSet l p, atomicLog l q = atomicLog l p := by
  cases l
  · simp [atomicSet,atomicLog]
  · simp only [atomicSet,atomicLog,ite_true]
    rw [Sieve.log_factors,Nat.prod_primeFactors_of_squarefree hs]

lemma atomic_limit (hl : 1 ≤ log n) (hp : p ≤ n) :
    0 ≤ atomicLog l p ∧ atomicLog l p ≤ log n := by
  cases l
  · exact ⟨zero_le_one,hl⟩
  · exact ⟨log_nn _,log_order hp⟩

lemma atomic_adjust (hl : 1 ≤ log n) (hn : 1 ≤ n) (ha : α < 1/4) (l r : Bool)
    (F : Finset (ℕ × ℕ)) : adjustable n 2 α (atomWeight l r F) := by
  intro v hv
  have he : ⌊(n:ℝ)^α⌋₊ ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      (by linarith : α ≤ 1)).trans_eq (Real.rpow_one _))
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hv).1
  obtain ⟨h0,h1⟩ := atomic_limit (l:=l) hl ((mem_Icc.mp ha).2.trans he)
  obtain ⟨h2,h3⟩ := atomic_limit (l:=r) hl ((mem_Icc.mp hb).2.trans he)
  rw [atomWeight,logPair]
  split
  · rw [abs_of_nonneg (mul_nonneg h0 h2),sq]
    exact mul_le_mul h1 h3 h2 (h0.trans h1)
  · rw [abs_zero]; exact sq_nonneg _

lemma atomic_at (hp : 0 < p) (ht : p < n) (hF : F ⊆ powerFamily n α) (l r : Bool) :
    testAt (powerFamily n α) (atomWeight l r F) n p = atomicSum l r F n p := by
  let H := (atomicSet l p ×ˢ atomicSet r (n-p)) ∩ F
  have hi : H ⊆ powerFamily n α := (inter_subset_right).trans hF
  have hu : (powerFamily n α).filter (fun v => v ∈ H) = H := by
    ext v
    exact mem_filter.trans ⟨And.right,fun h => ⟨hi h,h⟩⟩
  change _ = ∑ v ∈ H, logPair l r v
  rw [← hu,sum_filter,testAt]
  refine sum_congr rfl (fun v _ => ?_)
  simp only [H,mem_inter,mem_product,tag_iff hp,tag_iff (Nat.sub_pos_of_lt ht),
    atomWeight,Sweep.flag_iff]
  rw [ite_mul,mul_ite,mul_one,mul_zero,zero_mul,← ite_and]
  congr 1
  apply propext
  unfold Sweep.pick
  tauto

#print axioms tag_iff
#print axioms atomic_total
#print axioms atomic_limit
#print axioms atomic_adjust
#print axioms atomic_at

end ZwsAudit.PrimeMark
end
