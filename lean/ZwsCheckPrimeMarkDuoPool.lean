import ZwsCheckPrimeMarkEdgeDuo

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

lemma pool_no_edge (hy : 10 ≤ y) (h : ProductBox.corridor y n)
    (hp : p ∈ ProductBox.pool y) (hd : powerAt n (1/5) ≤ D) :
    ¬ onEdge (standard n) D p := by
  obtain ⟨r,s,t,he,rfl⟩ := ProductBox.in_pool.mp hp
  rintro ⟨d,hh,hdv⟩
  have hu : d ≤ y^18 := (mem_Ioc.mp hh).2.trans
    ((Nat.mul_le_mul (by omega : 8 ≤ y) (ProductBox.main_cut hy h).2).trans_eq
      (pow_succ' y 17).symm)
  have hr := (ProductBox.in_slice.mp he.1).1.pos
  have hs := (ProductBox.in_slice.mp he.2.1).1.pos
  have ht := (ProductBox.t_prime he).pos
  have hl := ProductBox.tiny_factor hy he (ProductBox.divisor_triad hy he
    (Nat.mem_divisors.mpr ⟨hdv,by positivity⟩) hu)
  exact (mem_Ioc.mp hh).1.not_ge (hl.trans ((pair_cut hy h).1.trans hd))

theorem old_outside (hy : 10 ≤ y) (hp : p ∈ ProductBox.picked y n)
    (hd : powerAt n (1/5) ≤ D) (H : ℕ) : p ∉ twinEdge n D H := by
  obtain ⟨hx,_,_,h,_⟩ := ProductBox.pair_info hy hp
  exact fun ht => pool_no_edge hy h hx hd (mem_filter.mp ht).2.1

lemma old_inside (hs : 14 ≤ dyad n) (hy : 10 ≤ y) :
    ProductBox.picked y n ⊆ twinSet n := by
  intro p hp
  obtain ⟨ha,hb,hc,hd,he⟩ := ProductBox.pair_info hy hp
  obtain ⟨_,h1,h2,h3,h4⟩ := ProductBox.pool_shape hy ha
  obtain ⟨_,h5,h6,h7,h8⟩ := ProductBox.pool_shape hy hb
  have ht : 3 ≤ sweepDepth n := by
    unfold sweepDepth
    exact le_trans (by decide : 3 ≤ (14:ℕ)^2) (Nat.pow_le_pow_left hs _)
  have hz := ProductBox.small_root hy hd (show 7 ≤ tunedLevel n by unfold tunedLevel;omega)
  simp only [twinSet,tunedSet,cleanCore,lowPeak,chosen,arena,mem_filter]
  exact ⟨⟨⟨⟨he,h1,h5⟩,hc.1,hc.2.1,fun q hq hv => hz.trans_lt (h4 q hq hv),
    fun q hq hv => hz.trans_lt (h8 q hq hv)⟩,max_le (h3.trans ht) (h7.trans ht)⟩,h2,h6⟩

lemma old_profile : ∀ᶠ n : ℕ in atTop, ∀ y, 10 ≤ y → ∀ p ∈ ProductBox.picked y n,
    Tune.profile (standard n) p ≤ -(log n/4) := by
  filter_upwards [Strip.typical 7 7 (by norm_num : (0:ℝ) < 1/4)] with n ht y hy p hp
  obtain ⟨hx,_,_,h,_⟩ := ProductBox.pair_info hy hp
  have hh := ProductBox.is_common hy le_rfl le_rfl hp
  have hm := ht (start n) (stop n) p (mem_filter.mp hh).1
  linarith only [(abs_le.mp hm).2,ProductBox.deep hy h hx]

#print axioms pool_no_edge
#print axioms old_outside
#print axioms old_inside
#print axioms old_profile

end ZwsAudit.PrimeMark
end
