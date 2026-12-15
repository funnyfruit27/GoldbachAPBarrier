import ZwsCheckPrimeMarkEdgeJoint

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

variable {u v w : ℕ → ℝ}

def lcmAt (z : ℕ × ℕ) := z.1.lcm z.2
def zipped (X Y : ℕ) (v w : ℕ → ℝ) (d : ℕ) :=
  ∑ z ∈ (atomBox X Y).filter (fun z => lcmAt z = d), v z.1 * w z.2

lemma lcm_box {z : ℕ × ℕ} (h : z ∈ atomBox X Y) : lcmAt z ∈ Icc 1 (X*Y) := by
  obtain ⟨ha,hb⟩ := mem_product.mp h
  obtain ⟨h1,h2⟩ := mem_Icc.mp ha
  obtain ⟨h3,h4⟩ := mem_Icc.mp hb
  exact mem_Icc.mpr ⟨Nat.lcm_pos h1 h3,(Nat.lcm_le_mul (hm:=h1) (hn:=h3)).trans (Nat.mul_le_mul h2 h4)⟩

lemma lcm_link (z : ℕ × ℕ) (p : ℕ) :
    divides (lcmAt z) p = divides z.1 p * divides z.2 p := by
  have hh : lcmAt z ∣ p ↔ z.1 ∣ p ∧ z.2 ∣ p :=
    ⟨fun h => ⟨(Nat.dvd_lcm_left ..).trans h,(Nat.dvd_lcm_right ..).trans h⟩,
      fun h => Nat.lcm_dvd h.1 h.2⟩
  by_cases h1 : z.1 ∣ p <;> by_cases h2 : z.2 ∣ p <;> simp [divides,hh,h1,h2]

lemma zip_stencil (X Y : ℕ) (v w : ℕ → ℝ) (p : ℕ) :
    stencil (X*Y) (zipped X Y v w) p = stencil X v p * stencil Y w p := by
  have hm := sum_fiberwise_of_maps_to (s:=atomBox X Y) (t:=Icc 1 (X*Y))
    (g:=lcmAt) (fun _ h => lcm_box h)
    (fun z => (v z.1 * w z.2) * divides (lcmAt z) p)
  calc
    _ = ∑ z ∈ atomBox X Y, (v z.1 * w z.2) * divides (lcmAt z) p := by
      rw [← hm,stencil]
      refine sum_congr rfl fun d _ => ?_
      rw [zipped,sum_mul]
      exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
    _ = _ := by
      rw [atomBox,sum_product,stencil,stencil,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [lcm_link]; ring

lemma zip_one (hx : 1 ≤ X) (hy : 1 ≤ Y) (v w : ℕ → ℝ) :
    zipped X Y v w 1 = v 1 * w 1 := by
  have h1 (u : ℕ → ℝ) (D : ℕ) (h : 1 ≤ D) : stencil D u 1 = u 1 := by
    rw [stencil,sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,h⟩)]
    · simp [divides]
    intro d _ hne
    simp [divides,hne]
  rw [← h1 (zipped X Y v w) (X*Y) (Nat.mul_pos hx hy),zip_stencil,h1 _ X hx,h1 _ Y hy]

lemma zip_size (hd : 1 ≤ d) (hv : ∀ j ∈ Icc 1 X, |v j| ≤ L)
    (hw : ∀ j ∈ Icc 1 Y, |w j| ≤ L) : |zipped X Y v w d| ≤
      L^2 * Rougher.tau d ^ 2 := by
  have hh : (atomBox X Y).filter (fun z => lcmAt z = d) ⊆ d.divisors ×ˢ d.divisors := by
    intro z hz
    rw [← (mem_filter.mp hz).2] at hd ⊢
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_left ..,Nat.ne_of_gt hd⟩,
      Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_right ..,Nat.ne_of_gt hd⟩⟩
  unfold zipped
  refine (abs_sum_le_sum_abs ..).trans ?_
  have ht : ∀ z ∈ (atomBox X Y).filter (fun z => lcmAt z = d),
      |v z.1 * w z.2| ≤ L^2 := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hz).1
    rw [abs_mul,sq]
    exact mul_le_mul (hv _ h1) (hw _ h2) (abs_nonneg _) ((abs_nonneg _).trans (hv _ h1))
  refine (sum_le_sum ht).trans ((sum_le_sum_of_subset_of_nonneg hh
    (fun _ _ _ => sq_nonneg L)).trans_eq ?_)
  rw [sum_const,card_product,nsmul_eq_mul,Nat.cast_mul,Rougher.tau]
  ring

#print axioms lcm_box
#print axioms lcm_link
#print axioms zip_stencil
#print axioms zip_one
#print axioms zip_size

end ZwsAudit.PrimeMark
end
