import ZwsCheckMarkedFactor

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

def unitSlice (e X r : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun s => s.Coprime e ∧ s*r ≤ X

def tied (e X r : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun q => q.gcd e = r ∧ (q/r).Coprime e

def partSigma (n e X r : ℕ) :=
  ∑ s ∈ unitSlice e X r, singularTermBinary s n

theorem slice_sum (n X : ℕ) (hr : r ∈ e.divisors) :
    ∑ q ∈ tied e X r, marker n e q =
      localMass n e * mob r * partSigma n e X r := by
  have hr0 := Nat.pos_of_mem_divisors hr
  have hr1 := Nat.dvd_of_mem_divisors hr
  rw [partSigma,mul_sum]
  symm
  refine sum_bij (fun s _ => s*r) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hx,hc,hu⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp hx).1 hr0,hu⟩,
      Nat.gcd_mul_of_coprime_of_dvd hc hr1,by rwa [Nat.mul_div_cancel _ hr0]⟩
  · intro x _ y _ hm
    exact Nat.eq_of_mul_eq_mul_right hr0 hm
  · intro q hq
    obtain ⟨hx,he,hc⟩ := mem_filter.mp hq
    have hd : r ∣ q := he ▸ Nat.gcd_dvd_left q e
    have hm := Nat.div_mul_cancel hd
    refine ⟨q/r,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd
      (mem_Icc.mp hx).1 hd) hr0,(Nat.div_le_self _ _).trans (mem_Icc.mp hx).2⟩,hc,
        hm.trans_le (mem_Icc.mp hx).2⟩,hm⟩
  · intro s hs
    exact (mark_product n hr1 (mem_filter.mp hs).2.1).symm

theorem slice_partition (he : 1 ≤ e) (n X : ℕ) :
    attached n e X = ∑ r ∈ e.divisors, ∑ q ∈ tied e X r, marker n e q := by
  change (∑ q ∈ Icc 1 X, marker n e q) = _
  simp only [tied,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  have h : q.gcd e ∈ e.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,by omega⟩
  rw [sum_eq_single_of_mem _ h]
  · simp only [true_and]
    split
    · rfl
    rename_i hc
    exact mark_zero n e hc
  intro r _ hr
  simp [Ne.symm hr]

theorem decomposition (he : 1 ≤ e) (n X : ℕ) :
    attached n e X = localMass n e * ∑ r ∈ e.divisors, mob r * partSigma n e X r := by
  rw [slice_partition he,mul_sum]
  exact sum_congr rfl fun r hr => (slice_sum n X hr).trans (mul_assoc ..)

#print axioms slice_sum
#print axioms slice_partition
#print axioms decomposition

end ZwsAudit.Marked
end
