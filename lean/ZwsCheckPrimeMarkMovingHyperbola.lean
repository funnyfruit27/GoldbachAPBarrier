import ZwsCheckPrimeMarkMovingDistribution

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

def family (X : ℕ) := ((Icc 1 X) ×ˢ (Icc 1 X)).filter
  fun v => 1 < v.1*v.2 ∧ v.1*v.2 ≤ X
def viable (y X : ℕ) := (family X).filter (goodIndex y)

lemma family_iff {v : ℕ × ℕ} :
    v ∈ family X ↔ 1 < v.1*v.2 ∧ v.1*v.2 ≤ X := by
  rw [family,mem_filter]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  have hu := Nat.pos_of_mul_pos_left (zero_lt_one.trans h.1)
  have ht := Nat.pos_of_mul_pos_right (zero_lt_one.trans h.1)
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨ht,(Nat.le_mul_of_pos_right _ hu).trans h.2⟩,
    mem_Icc.mpr ⟨hu,(Nat.le_mul_of_pos_left _ ht).trans h.2⟩⟩

lemma family_card (X : ℕ) : ((family X).card:ℝ) ≤ X*(1+log X)^2 := by
  let W := (Icc 1 X) ×ˢ (Icc 1 X)
  have hh := harmonic_le_one_add_log X
  rw [harmonic_eq_sum_Icc] at hh
  simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  have hu : family X ⊆ W := filter_subset ..
  have he : ∑ v ∈ W, (v.1:ℝ)⁻¹ * (v.2:ℝ)⁻¹ = (∑ d ∈ Icc 1 X, (d:ℝ)⁻¹)^2 := by
    rw [sq,sum_mul]
    simp only [W,sum_product,mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hh 2) (Nat.cast_nonneg X))
  rw [← he,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hu (fun v _ _ => by positivity))
  rw [← mul_one ((family X).card:ℝ),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun v hv => ?_
  have h := family_iff.mp hv
  have ht : (0:ℝ) < v.1*v.2 := by exact_mod_cast zero_lt_one.trans h.1
  rw [← mul_inv,← div_eq_mul_inv,one_le_div ht]
  exact_mod_cast h.2

def spanLimit (n k : ℕ) := standard n / (cut n k)^5

lemma family_fit (hh : 1 ≤ cut n k)
    (ht : ((1:ℝ)+log n)^2 ≤ cut n k) (i : ℕ) :
    Allowed n i k (viable (cut n i) (spanLimit n k)) := by
  let X := spanLimit n k
  have hu : X * cut n k ^ 5 ≤ standard n := Nat.div_mul_le_self _ _
  have hl : X ≤ n := (Nat.div_le_self ..).trans (by rw [std_cut];exact cut_below ..)
  have hc : (family X).card ≤ X * cut n k := by
    have he : (1+log X)^2 ≤ (cut n k:ℝ) := by
      refine le_trans ?_ ht
      exact pow_le_pow_left₀ (add_nonneg zero_le_one (log_nn _))
        (add_le_add le_rfl (log_order hl)) _
    exact_mod_cast (family_card X).trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg X))
  constructor
  · have ha := (card_le_card (show viable (cut n i) X ⊆ family X from filter_subset ..)).trans hc
    refine (Nat.mul_le_mul_right _ ha).trans ?_
    rw [mul_assoc,← pow_succ']
    exact hu
  · exact fun _ hv => (mem_filter.mp hv).2
  intro v hv
  exact (Nat.mul_le_mul (family_iff.mp (mem_filter.mp hv).1).2
    (Nat.pow_le_pow_right hh (by decide : 4 ≤ 5))).trans hu

#print axioms family_iff
#print axioms family_card
#print axioms family_fit

end ZwsAudit.PrimeMark
end
