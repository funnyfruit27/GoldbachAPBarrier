import ZwsCheckPrimeMarkFeatured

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

lemma readable (hp : p ∈ bin n l j) (he : menu z k (n-p) = U) :
    p < n ∧ 0 < modulus U ∧ modulus U ∣ n-p ∧
      cut n (primaryLevel l)^U.card ≤ modulus U := by
  have hy : node n (primaryLevel l) (n-p) := node_at (full n) hp true
  have hz := hy.1
  obtain ⟨hm,_,_⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hh := (mem_filter.mp (mem_filter.mp hm).1).2.2.2.2
  have hu : U ⊆ marked z (n-p) := by rw [← he]; exact filter_subset ..
  have ht : ∀ r ∈ U, Nat.Prime r := fun r hr => ((small_mem hz).mp (hu hr)).1
  have hd : ∀ r ∈ U, r ∣ n-p := fun r hr => ((small_mem hz).mp (hu hr)).2.1
  refine ⟨Nat.sub_pos_iff_lt.mp hz,mod_pos ht,(mod_dvd ht).mpr hd,?_⟩
  have hs : (∏ _r ∈ U, cut n (primaryLevel l)) ≤ ∏ r ∈ U, r :=
    prod_le_prod fun r hr => (hh r (ht r hr) (hd r hr)).le
  rwa [prod_const] at hs

set_option maxHeartbeats 200000 in
lemma multiple_count (hx : ∀ p ∈ U, p < n ∧ 0 < d ∧ d ∣ n-p ∧ z ≤ d) :
    (U.card:ℝ) * z ≤ n := by
  by_cases he : U.Nonempty
  · obtain ⟨p,hp⟩ := he
    obtain ⟨_,h1,_,hb⟩ := hx p hp
    have hd : ∀ x ∈ U, d ∣ n-x := fun x hx' => (hx x hx').2.2.1
    have hc := Center.count_dvd (U:=U) (n:=n) (fun x hx' => (hx x hx').1) d
    rw [filter_true_of_mem hd,le_div_iff₀ (Nat.cast_pos.mpr h1)] at hc
    exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) (Nat.cast_nonneg _)) hc
  simp [not_nonempty_iff_eq_empty.mp he]

set_option maxHeartbeats 200000 in
lemma grouped_count (hu : U ⊆ bin n l j)
    (hw : ∀ p ∈ U, menu z k (n-p) = V) :
    (U.card:ℝ) * (cut n (primaryLevel l):ℝ)^V.card ≤ n := by
  rw [← Nat.cast_pow]
  exact multiple_count (d:=modulus V) (fun p hp => readable (hu hp) (hw p hp))

lemma bin_cap (hu : U ⊆ bin n l j) (b : Signature) (h k : ℕ) :
    ((fiber n l h k U b).card:ℝ) * (cut n (primaryLevel l):ℝ)^b.2.card ≤ n := by
  refine grouped_count (k:=k) (z:=baseCut n l) ((filter_subset ..).trans hu) ?_
  intro p hp
  exact congrArg Prod.snd (mem_filter.mp hp).2

lemma reward_cap (hy : 65536 ≤ cut n 6) (hj : 6 ≤ j) (hz : 1 ≤ cut n j)
    (hu : u ≤ 15*l) {b : Signature} (hb : b ∈ featured n l j h k) :
    reward n l j h k u b * (cut n (primaryLevel l):ℝ)^k ≤ (n:ℝ) * log n^2 := by
  have hx := bin_cap (cluster_sub n l j u) b h k
  rw [(mem_filter.mp hb).2.2] at hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (sq_nonneg _))
  rw [mul_right_comm _ _ (log n^2),← nsmul_eq_mul,← sum_const]
  exact mul_le_mul_of_nonneg_right
    (sum_le_sum fun p hp => (point_model hy hj hz hu (mem_filter.mp hp).1).2.1)
    (by positivity)

#print axioms readable
#print axioms multiple_count
#print axioms grouped_count
#print axioms bin_cap
#print axioms reward_cap

end ZwsAudit.PrimeMark
end
