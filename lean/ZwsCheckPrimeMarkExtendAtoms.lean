import ZwsCheckPrimeMarkExtendFull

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

lemma tagged_inside {v : ℕ × ℕ} (hf : v ∈ focusBox D E)
    (ht : atomicTag l v.1 ∧ atomicTag r v.2) : v ∈ primeBox D E := by
  obtain ⟨ha,hb⟩ := mem_erase.mp hf
  have hd (u : Bool) (i : ℕ) (hv : atomicTag u i) : i=1 ∨ i.Prime := by
    cases u
    · exact Or.inl hv
    · exact Or.inr hv
  obtain ⟨hh,hu⟩ := mem_product.mp hb
  exact mem_erase.mpr ⟨ha,mem_product.mpr ⟨mem_filter.mpr ⟨hh,hd _ _ ht.1⟩,
    mem_filter.mpr ⟨hu,hd _ _ ht.2⟩⟩⟩

lemma rectangular_at (hp : 0 < p) (ht : p < n) (hf : F ⊆ focusBox D E) (l r : Bool) :
    testAt (primeBox D E) (atomWeight l r F) n p = atomicSum l r F n p := by
  let H := (atomicSet l p ×ˢ atomicSet r (n-p)) ∩ F
  have hi : H ⊆ primeBox D E := by
    intro v hv
    obtain ⟨hh,ha⟩ := mem_inter.mp hv
    obtain ⟨hb,hc⟩ := mem_product.mp hh
    exact tagged_inside (l:=l) (r:=r) (hf ha) ⟨(tag_iff hp).mp hb |>.1,
      (tag_iff (Nat.sub_pos_of_lt ht)).mp hc |>.1⟩
  have hu : (primeBox D E).filter (fun v => v ∈ H) = H := by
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

lemma rectangular_limit (hd : D ≤ n) (he : E ≤ n) (hl : 1 ≤ log n)
    (l r : Bool) (F : Finset (ℕ × ℕ)) :
    ∀ v ∈ primeBox D E, |atomWeight l r F v| ≤ log n ^ 2 := by
  intro v hv
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_erase.mp (primeBox_sub hv)).2
  obtain ⟨h0,h1⟩ := atomic_limit (l:=l) hl ((mem_Icc.mp ha).2.trans hd)
  obtain ⟨h2,h3⟩ := atomic_limit (l:=r) hl ((mem_Icc.mp hb).2.trans he)
  rw [atomWeight,logPair]
  split
  · rw [abs_of_nonneg (mul_nonneg h0 h2),sq]
    exact mul_le_mul h1 h3 h2 (h0.trans h1)
  · rw [abs_zero]; exact sq_nonneg _


def boxWeight (n D E : ℕ) (w : ℕ × ℕ → ℝ) (p : ℕ) :=
  testAt (primeBox D E) w n p * signedValue n p

lemma box_term {w : ℕ × ℕ → ℝ} (hw : ∀ v ∈ primeBox D E, |w v| ≤ log n^2) (a b : ℕ) :
    |∑ p ∈ tunedSet n a b, boxWeight n D E w p| ≤ log n^2 * boxCost n a b D E := by
  simp only [boxWeight,testAt,sum_mul,boxCost,Sweep.variation,mul_assoc]
  rw [sum_comm,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun v hv => ?_)
  rw [← mul_sum,abs_mul]
  exact mul_le_mul_of_nonneg_right (hw v hv) (abs_nonneg _)

#print axioms tagged_inside
#print axioms rectangular_at
#print axioms rectangular_limit
#print axioms box_term

end ZwsAudit.PrimeMark
end
