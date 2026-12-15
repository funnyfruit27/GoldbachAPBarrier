import ZwsCheckPrimeMarkMixedPositive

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

lemma pair_cut (hy : 10 ≤ y) (h : ProductBox.corridor y n) :
    y^12 ≤ powerAt n (1/5) ∧ powerAt n (1/5) ≤ y^18 := by
  have hl : (1:ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have ha : (y:ℝ)^64 ≤ n := by exact_mod_cast ProductBox.room_lower h
  have hb : (n:ℝ) ≤ (y:ℝ)^66 := by exact_mod_cast ProductBox.room_upper hy h
  constructor
  · apply Nat.le_floor
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) ha (by norm_num : (0:ℝ) ≤ 1/5))
    rw [Nat.cast_pow,← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg y)]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  apply Nat.floor_le_of_le
  refine le_trans (Real.rpow_le_rpow (Nat.cast_nonneg n) hb (by norm_num : (0:ℝ) ≤ 1/5)) ?_
  rw [Nat.cast_pow,← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg y)]
  exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)


lemma two_in_pool (hy : 10 ≤ y) (hp : p ∈ ProductBox.pool y)
    (hl : y^12 ≤ z) (hu : z ≤ y^18) : lowCount z p = 2 := by
  obtain ⟨r,s,t,hv,rfl⟩ := ProductBox.in_pool.mp hp
  obtain ⟨hr,_,hr'⟩ := ProductBox.in_slice.mp hv.1
  obtain ⟨hs,_,hs'⟩ := ProductBox.in_slice.mp hv.2.1
  have hrz : r ≤ z := hr'.trans
    ((Nat.pow_le_pow_right (by omega : 1 ≤ y) (by decide : 10 ≤ 12)).trans hl)
  have hsz : s ≤ z := hs'.trans hl
  have hp' := Nat.mul_pos (Nat.mul_pos hr.pos hs.pos) (ProductBox.t_prime hv).pos
  have hh : Twins.hits (Nat.primesLE z) (r*s*t) = {r,s} := by
    ext q
    simp only [Twins.hits,mem_filter,Nat.mem_primesLE,mem_insert,mem_singleton]
    refine ⟨fun h => ?_,fun h => ?_⟩
    · exact (ProductBox.divisor_triad hy hv (Nat.mem_divisors.mpr ⟨h.2,hp'.ne'⟩)
        (h.1.1.trans hu)).resolve_left h.1.2.ne_one
    · rcases h with rfl|rfl
      · exact ⟨⟨hrz,hr⟩,dvd_mul_of_dvd_left (dvd_mul_right ..) t⟩
      exact ⟨⟨hsz,hs⟩,dvd_mul_of_dvd_left (dvd_mul_left ..) t⟩
  rw [lowCount,hh,card_pair (ProductBox.part_steps hy hv).2.1.ne]

theorem old_pair_positive_rule (hy : 10 ≤ y) (hp : p ∈ ProductBox.picked y n) :
    survivor 2 (powerAt n (1/5)) (n-p) = 0 := by
  obtain ⟨_,h2,_,h3,_⟩ := ProductBox.pair_info hy hp
  obtain ⟨hl,hu⟩ := pair_cut hy h3
  rw [survivor_zero,two_in_pool hy h2 hl hu]
  omega

lemma product_saving (hn : 1 ≤ n) (hj : (j:ℝ)*α ≤ β) :
    powerAt n α ^ j ≤ powerAt n β := by
  unfold powerAt
  apply Nat.le_floor
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) j).trans ?_
  rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg n)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

#print axioms pair_cut
#print axioms two_in_pool
#print axioms old_pair_positive_rule
#print axioms product_saving

end ZwsAudit.PrimeMark
end
