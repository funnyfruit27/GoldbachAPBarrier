import ZwsCheckPrimeMarkEdgeMoment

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

local notation "τ" => Rougher.tau
variable {F : Finset (ℕ × ℕ)}

def markWeight (s t : ℕ) (v : ℕ × ℕ) := τ v.1 ^ s * τ v.2 ^ t

lemma mark_nn (s t : ℕ) (v : ℕ × ℕ) : 0 ≤ markWeight s t v :=
  mul_nonneg (pow_nonneg (tau_nn _) _) (pow_nonneg (tau_nn _) _)

lemma all_marks (hp : 0 < p) (ht : p < n) (s t : ℕ) :
    ∑ v ∈ F, markWeight s t v * |Sweep.flag n p v| ≤
    τ p^(s+1) * τ (n-p)^(t+1) := by
  have hx := Nat.sub_pos_of_lt ht
  have hs : F.filter (Sweep.pick n p) ⊆ p.divisors ×ˢ (n-p).divisors := by
    intro v hv
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hv
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h1,hp.ne'⟩,Nat.mem_divisors.mpr ⟨h2,hx.ne'⟩⟩
  simp only [flag_iff,abs_ite,abs_zero,abs_one,mul_ite,mul_one,mul_zero,← sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun v _ _ => mark_nn s t v)).trans ?_
  calc
    _ ≤ ∑ _ ∈ p.divisors ×ˢ (n-p).divisors, τ p^s * τ (n-p)^t := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨ha,hb⟩ := mem_product.mp hv
      exact mul_le_mul (pow_le_pow_left₀ (tau_nn _) (divides_tau hp
        (Nat.dvd_of_mem_divisors ha)) _) (pow_le_pow_left₀ (tau_nn _) (divides_tau hx
        (Nat.dvd_of_mem_divisors hb)) _) (pow_nonneg (tau_nn _) _) (pow_nonneg (tau_nn _) _)
    _ = _ := by
      rw [sum_const,card_product,nsmul_eq_mul,Nat.cast_mul]
      unfold Rougher.tau
      ring

lemma rough_signal (hn : 4096 ≤ n) (hp : 0 < p) (ht : p ≤ n) :
    |signedValue n p| ≤ 66 * envelope n ^ 4 * τ p := by
  have hq := standard_upper hn
  have h1 := point_profile (by omega : 1 ≤ n) hq.2 hq.1 hp ht
  have h2 := (log_order (Nat.sub_le n p)).trans (log_env n)
  rw [signedValue,baseValue,abs_mul,abs_of_nonneg (log_nn _)]
  refine (mul_le_mul h1 h2 (log_nn _) (abs_nonneg _ |>.trans h1)).trans_eq ?_
  ring

def markGross (n s t : ℕ) (F : Finset (ℕ × ℕ)) (U : Finset ℕ) :=
  ∑ v ∈ F, markWeight s t v * |∑ p ∈ U, Sweep.flag n p v * signedValue n p|

lemma gross_point (hn : 4096 ≤ n) (hp : 0 < p) (ht : p < n) (s t : ℕ) :
    ∑ v ∈ F, markWeight s t v * |Sweep.flag n p v * signedValue n p| ≤
      66 * envelope n ^ 4 * (τ p^(s+2+(t+1)) + τ (n-p)^(s+2+(t+1))) := by
  simp only [abs_mul,← mul_assoc,← sum_mul]
  refine (mul_le_mul (all_marks hp ht s t) (rough_signal hn hp ht.le)
    (abs_nonneg _) (mul_nonneg (pow_nonneg (tau_nn _) _) (pow_nonneg (tau_nn _) _))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tau_pair p (n-p) (s+2) (t+1)) (by positivity))
  apply le_of_eq
  ring

lemma pair_moment (hn : 1 ≤ n) (hu : U ⊆ Ioo 0 n) (k : ℕ) :
    ∑ p ∈ U, (τ p^k + τ (n-p)^k) ≤ 2 * (n * envelope n ^ (2^k)) := by
  have h1 : U ⊆ Icc 1 n := fun p hp =>
    mem_Icc.mpr ⟨(mem_Ioo.mp (hu hp)).1,(mem_Ioo.mp (hu hp)).2.le⟩
  have hi : Set.InjOn (fun p => n-p) U := by
    intro p hp q hq hh
    have := mem_Ioo.mp (hu hp)
    have := mem_Ioo.mp (hu hq)
    dsimp at hh
    omega
  have h2 : U.image (fun p => n-p) ⊆ Icc 1 n := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt (mem_Ioo.mp (hu hq)).2,Nat.sub_le ..⟩
  have hh (V : Finset ℕ) (hs : V ⊆ Icc 1 n) : ∑ p ∈ V, τ p^k ≤ n * envelope n ^ (2^k) :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => pow_nonneg (tau_nn _) _)).trans
      (divisor_moment hn k)
  rw [sum_add_distrib,two_mul]
  have hs := hh _ h2
  rw [sum_image hi] at hs
  exact add_le_add (hh _ h1) hs

theorem gross_moment (hn : 4096 ≤ n) (hu : U ⊆ Ioo 0 n) (s t : ℕ) (F : Finset (ℕ × ℕ)) :
    markGross n s t F U ≤ 132 * n * envelope n ^ (4+2^(s+2+(t+1))) := by
  have hh := mul_le_mul_of_nonneg_left (pair_moment (by omega : 1 ≤ n) hu (s+2+(t+1)))
    (by positivity : 0 ≤ 66 * envelope n ^ 4)
  refine le_trans ?_ (hh.trans_eq (by rw [pow_add]; ring))
  rw [markGross,mul_sum]
  refine (sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left
    (abs_sum_le_sum_abs _ _) (mark_nn s t v))).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun p hp => gross_point hn (mem_Ioo.mp (hu hp)).1
    (mem_Ioo.mp (hu hp)).2 s t

#print axioms mark_nn
#print axioms all_marks
#print axioms rough_signal
#print axioms gross_point
#print axioms pair_moment
#print axioms gross_moment

end ZwsAudit.PrimeMark
end
