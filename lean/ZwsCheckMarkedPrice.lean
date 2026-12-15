import ZwsCheckMarkedGroup

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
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
open ZwsAudit.Rougher
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def tax (n X : ℕ) := ∑ q ∈ Icc 1 X, (q:ℝ) * |singularTermBinary q n|

lemma tax_nn (n X : ℕ) : 0 ≤ tax n X := by unfold tax;positivity

lemma unit_cost (e n X r : ℕ) :
    X * |partSigma n e X r - partSigma n e X 1| ≤ r * tax n X := by
  have hs : unitSlice e X r ⊆ unitSlice e X 1 := by
    intro q hq
    obtain ⟨hx,hh,_⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hx,hh,by simpa using (mem_Icc.mp hx).2⟩
  let D := unitSlice e X 1 \ unitSlice e X r
  have hd : D ⊆ Icc 1 X := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).1
  have hb (q) (h : q ∈ D) : X < q*r := by
    obtain ⟨hu,hv⟩ := mem_sdiff.mp h
    exact lt_of_not_ge fun he => hv (mem_filter.mpr ⟨(mem_filter.mp hu).1,
      (mem_filter.mp hu).2.1,he⟩)
  rw [abs_sub_comm,partSigma,partSigma,← sum_sdiff_eq_sub hs]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (Nat.cast_nonneg X)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hd
    (f:=fun q : ℕ => (q:ℝ) * |singularTermBinary q n|) (by intros;positivity)) (Nat.cast_nonneg r))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun q hq => ?_
  rw [← mul_assoc,mul_comm (r:ℝ),← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb q hq).le) (abs_nonneg _)

lemma attached_zero (he : 1 < e) (n X : ℕ) :
    attached n e X =
      localMass n e * ∑ r ∈ e.divisors, mob r * (partSigma n e X r - partSigma n e X 1) := by
  rw [decomposition (by omega : 1 ≤ e)]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,mobius_zero he,zero_mul,sub_zero]

theorem attached_cost (he : 1 < e) (n X : ℕ) :
    X * |attached n e X| ≤ tau e ^ 2 * tax n X := by
  have hv : localMass n e * e ≤ tau e := by
    rw [localMass]
    split
    · rw [mul_comm,← div_eq_mul_inv]
      exact card_price _
    rw [zero_mul]
    exact tau_nn e
  have hs := mass_nonneg n e
  have ht := tax_nn n X
  have hτ := tau_nn e
  rw [attached_zero he,abs_mul,abs_of_nonneg hs,mul_left_comm]
  calc
    _ ≤ localMass n e * (tau e * (e * tax n X)) := by
      apply mul_le_mul_of_nonneg_left _ hs
      refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (Nat.cast_nonneg X)).trans ?_
      rw [mul_sum,tau,← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun r hr => ?_
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (Zero.mob_le _))
        (Nat.cast_nonneg _)).trans ((unit_cost e n X r).trans ?_)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_dvd (by omega)
        (Nat.dvd_of_mem_divisors hr))) ht
    _ = localMass n e * e * (tau e * tax n X) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ tau e * tax n X)).trans_eq
      (by ring)

#print axioms unit_cost
#print axioms attached_zero
#print axioms attached_cost

end ZwsAudit.Marked
end
