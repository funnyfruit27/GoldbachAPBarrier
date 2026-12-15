import ZwsCheckPrimeMarkBandTest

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

lemma band_pool (hy : 10 ≤ y) (hp : p ∈ ProductBox.pool y) :
    (bandHits y 9 p).card = 1 ∧ (bandHits y 11 p).card = 1 := by
  obtain ⟨r,s,t,hv,rfl⟩ := ProductBox.in_pool.mp hp
  have hr := hv.1
  have hs := hv.2.1
  have hy' : 1 ≤ y := by omega
  have hp' := Nat.mul_pos (Nat.mul_pos (band_prime y 9 r hr).pos
    (band_prime y 11 s hs).pos) (ProductBox.t_prime hv).pos
  have small (k : ℕ) (hk : k ≤ 11) (q : ℕ) (hq : q ∈ bandHits y k (r*s*t)) :
      q = r ∨ q = s := by
    obtain ⟨hh,hd⟩ := mem_filter.mp hq
    have hh' := ProductBox.in_slice.mp hh
    have hu : q ≤ y^18 := hh'.2.2.trans (Nat.pow_le_pow_right hy' (by omega))
    exact (ProductBox.divisor_triad hy hv (Nat.mem_divisors.mpr ⟨hd,hp'.ne'⟩)
      hu).resolve_left hh'.1.ne_one
  have hd := disjoint_left.mp (band_disjoint hy')
  have he : bandHits y 9 (r*s*t) = {r} := by
    ext q
    rw [mem_singleton]
    constructor
    · intro h
      rcases small 9 (by decide) q h with h1|rfl
      · exact h1
      exact (hd (mem_filter.mp h).1 hs).elim
    rintro rfl
    exact mem_filter.mpr ⟨hr,dvd_mul_of_dvd_left (dvd_mul_right ..) t⟩
  have hf : bandHits y 11 (r*s*t) = {s} := by
    ext q
    rw [mem_singleton]
    constructor
    · intro h
      rcases small 11 le_rfl q h with rfl|h1
      · exact (hd hr (mem_filter.mp h).1).elim
      exact h1
    rintro rfl
    exact mem_filter.mpr ⟨hs,dvd_mul_of_dvd_left (dvd_mul_left ..) t⟩
  rw [he,hf,card_singleton,card_singleton]
  exact ⟨rfl,rfl⟩

theorem bounded_two (ha : activeWindow n y) (hp : 0 < p) (hn : p ≤ n) :
    0 ≤ twoWeight y p ∧ twoWeight y p ≤ 102/77 :=
  band_range (band_budget ha hp hn)

theorem bounded_pool (hy : 10 ≤ y) (hp : p ∈ ProductBox.picked y n) :
    activeWindow n y ∧ twoWeight y (n-p) = 0 := by
  obtain ⟨_,hm,_,h,_⟩ := ProductBox.pair_info hy hp
  obtain ⟨hl,hr⟩ := band_pool hy hm
  refine ⟨active_old hy h,?_⟩
  rw [twoWeight,hl,hr,band_zeros (by decide)]
  exact .inl ⟨rfl,.inl rfl⟩

#print axioms band_pool
#print axioms bounded_two
#print axioms bounded_pool

end ZwsAudit.PrimeMark
end
