import ZwsCheckPrimeMarkMixedGross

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

lemma tight_ratio (hn : 1 ≤ n) (he : E ≤ n) :
    ∑ q ∈ Icc 1 E, commonRatio n q ≤ Rougher.tau n * (1+log n) := by
  let f := fun q : ℕ => (q.gcd n,q / q.gcd n)
  let v := fun z : ℕ × ℕ => (z.2:ℝ)⁻¹
  have h1 (q) (hq : q ∈ Icc 1 E) : 1 ≤ q.gcd n ∧ q.gcd n * (q / q.gcd n) = q :=
    ⟨Nat.gcd_pos_of_pos_left n (mem_Icc.mp hq).1,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)⟩
  have hi : Set.InjOn f (Icc 1 E) := by
    intro p hp q hq h
    have hh := congrArg (fun z : ℕ × ℕ => z.1*z.2) h
    exact (h1 p hp).2.symm.trans (hh.trans (h1 q hq).2)
  have hs : (Icc 1 E).image f ⊆ n.divisors ×ˢ Icc 1 E := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    have ht := (h1 q hq).2
    obtain ⟨ha,hb⟩ := mem_Icc.mp hq
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,by omega⟩,
      mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left ..)) (h1 q hq).1,
        (Nat.div_le_self ..).trans hb⟩⟩
  calc
    _ = ∑ z ∈ (Icc 1 E).image f, v z := by
      rw [sum_image hi]
      refine sum_congr rfl fun q hq => ?_
      have hh := (h1 q hq).1
      have ht := congrArg (fun x : ℕ => (x:ℝ)) (h1 q hq).2
      simp only [Nat.cast_mul] at ht
      change (q.gcd n:ℝ)/q = (↑(q / q.gcd n):ℝ)⁻¹
      rw [← ht,div_eq_mul_inv,mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    _ ≤ ∑ z ∈ n.divisors ×ˢ Icc 1 E, v z := sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => by unfold v;positivity)
    _ ≤ _ := by
      simp only [v,sum_product,sum_const,nsmul_eq_mul]
      exact mul_le_mul le_rfl
        (Balance.inverse_sum hn he)
        (sum_nonneg (fun _ _ => by positivity)) (Rougher.tau_nn n)

def mixedGrid (D E : ℕ) := Icc 1 D ×ˢ Icc 2 E

lemma mixed_span {v : ℕ × ℕ} (h : Ready n (standard n) C T)
    (hg : Extended n D E K) (hc : divisorCap n K) (hv : v ∈ mixedGrid D E)
    (hu : u ∈ Icc 1 K) (hw : w ∈ Icc 1 K) :
    DivisorSpan n (standard n) K v.1 v.2 (v.1.lcm u) (v.2.lcm w) := by
  obtain ⟨hl,hr⟩ := mem_product.mp hv
  obtain ⟨h1,h2⟩ := mem_Icc.mp hl
  obtain ⟨h3,h4⟩ := mem_Icc.mp hr
  obtain ⟨hu1,hu2⟩ := mem_Icc.mp hu
  obtain ⟨hw1,hw2⟩ := mem_Icc.mp hw
  have hk : K ≤ K^4 := by simpa using Nat.pow_le_pow_right hg.1 (by decide : 1 ≤ 4)
  have hq : 1 ≤ v.2 := by omega
  have he := Nat.lcm_pos h1 hu1
  have hd := Nat.lcm_pos hq hw1
  have hb := Nat.le_of_dvd (Nat.mul_pos h1 hu1) (Nat.lcm_dvd_mul v.1 u)
  have hp := Nat.le_of_dvd (Nat.mul_pos hq hw1) (Nat.lcm_dvd_mul v.2 w)
  have h5 := hb.trans ((Nat.mul_le_mul h2 (hu2.trans hk)).trans hg.long.low)
  have h6 := hp.trans (Nat.mul_le_mul_left _ hw2)
  have h7 := hp.trans ((Nat.mul_le_mul h4 (hw2.trans hk)).trans hg.2.2)
  refine ⟨h.startQ,hc,⟨he,Nat.dvd_lcm_left ..⟩,⟨hd,Nat.dvd_lcm_left ..⟩,h3,
    ⟨h5,lt_of_lt_of_le (show 1 < v.2 from h3)
      (Nat.le_of_dvd hd (Nat.dvd_lcm_left ..)),h6⟩,?_⟩
  have hh := standard_square (by decide : 2 ≤ 2) n
  rw [← std_cut,← sq,sq ((standard n)^2)] at hh
  exact (Nat.le_of_dvd (Nat.mul_pos he hd) (Nat.lcm_dvd_mul ..)).trans
    ((Nat.mul_le_mul (h5.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)) h7).trans hh)

lemma mixed_payment (h : Ready n (standard n) C T) (he : Economy n K C)
    (hc : divisorCap n K) (hg : Extended n D E K) :
    (K:ℝ)^2 * mixedGross n (standard n) K D E C ≤ 8 * (n:ℝ) / K := by
  have hk := he.1
  have hy := (Nat.le_mul_of_pos_right _ (Nat.pow_pos hk)).trans hg.2.2
  have hw := (standard_sq_small h).trans (((full n).frame h.big h.high).sorted.trans
    ((full n).frame h.big h.high).ab.2.2)
  have h0 := mul_le_mul_of_nonneg_left (mixed_area n (standard n) K D E he.2.1)
    (by positivity : (0:ℝ) ≤ K^3)
  rw [le_div_iff₀ (by positivity : 0 < (K:ℝ))]
  linarith only [h0,mixed_total_small he hc h.pos h.startQ hg.2.1 (hy.trans hw),
    small_cross he hg.long.low hy,small_axis he hg.2.2,Nat.cast_nonneg (α:=ℝ) n]

#print axioms tight_ratio
#print axioms mixed_span
#print axioms mixed_payment

end ZwsAudit.PrimeMark
end
