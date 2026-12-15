import ZwsCheckPrimeMarkMixedTail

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

def commonRatio (n q : ℕ) := (q.gcd n:ℝ) / q

def divisorSpill (n Q K q : ℕ) :=
  envelope n * (K:ℝ)^2 * commonRatio n q / Q

lemma ratio_nn (n q : ℕ) : 0 ≤ commonRatio n q := by unfold commonRatio; positivity

lemma divisor_nn (n Q K q : ℕ) : 0 ≤ divisorSpill n Q K q := by
  have := ratio_nn n q
  have := env_nn n
  unfold divisorSpill
  positivity

lemma common_bound (hm : 1 ≤ m) (hq : 1 ≤ q) (hd : q ∣ m) (hb : B ≡ n [MOD q]) :
    (m.gcd B:ℝ) ≤ m * commonRatio n q := by
  rw [commonRatio,← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < q)]
  exact_mod_cast gcd_fraction hm hd hb

lemma mixed_tail (hn : 1 ≤ n) (hc : divisorCap n K) (hm : m ∈ Icc 1 n)
    (hq : 1 ≤ q) (hd : q ∣ m) (hb : B ≡ n [MOD q]) (hQ : 1 ≤ Q) (hx : Q ≤ X) :
    |partialLocal B m X - localMass B m| ≤ divisorSpill n Q K q := by
  have h1 := (mem_Icc.mp hm).1
  have := env_nn n
  have hv : 0 < (m:ℝ) := by positivity
  rw [abs_sub_comm,divisorSpill,le_div_iff₀ (by positivity : 0 < (Q:ℝ))]
  apply le_of_mul_le_mul_left _ hv
  rw [← mul_assoc,← abs_of_pos hv,← abs_mul,truncated_identity h1]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..)
    (Nat.cast_nonneg Q)).trans ?_
  rw [sum_mul,abs_of_pos hv]
  refine le_trans (sum_le_sum (fun d h => fourier_cap hn hc hm
    (Nat.dvd_of_mem_divisors (mem_filter.mp h).1)
    (lt_of_le_of_lt hx (mem_filter.mp h).2) B)) ?_
  rw [sum_const,nsmul_eq_mul]
  have hg : ((m.divisors.filter (X < ·)).card:ℝ) ≤ K :=
    (Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans (hc m hm)
  have hw := mul_le_mul_of_nonneg_left (common_bound h1 hq hd hb)
    (by positivity : 0 ≤ (K:ℝ)*envelope n*K)
  have ht := mul_le_mul_of_nonneg_right hg
    (by positivity : 0 ≤ envelope n * ((K:ℝ)*m.gcd B))
  linarith only [ht,hw]

lemma ratio_total (hn : 1 ≤ n) (he : E ≤ n) (hc : divisorCap n K) :
    ∑ q ∈ Icc 1 E, commonRatio n q ≤ K * envelope n := by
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
      exact mul_le_mul (hc _ (mem_Icc.mpr ⟨hn,le_rfl⟩))
        ((Balance.inverse_sum hn he).trans (env_big n))
        (sum_nonneg (fun _ _ => by positivity)) (Nat.cast_nonneg _)

#print axioms ratio_nn
#print axioms divisor_nn
#print axioms common_bound
#print axioms mixed_tail
#print axioms ratio_total

end ZwsAudit.PrimeMark
end
