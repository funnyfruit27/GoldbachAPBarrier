import ZwsCheckPrimeMarkMixedWeights
import ZwsCheckProductBoxMain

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

lemma mob_rule (E : ℕ) : unitRule E mob :=
  ⟨Zero.mob1,fun d _ => Zero.mob_le d⟩

lemma mob_all (hb : 1 < b) (he : b ≤ E) : stencil E mob b = 0 := by
  rw [stencil_apply hb.le,← Hinge.mobius_zero hb]
  refine sum_congr rfl fun d hd => ?_
  exact ite_eq_left ((Nat.le_of_dvd (by omega : 0 < b) (Nat.dvd_of_mem_divisors hd)).trans he)

lemma mob_exclude (hb : 1 < b) (he : b ≤ E) (ht : t.Prime) (hx : E < t) :
    stencil E mob (b*t) = 0 := by
  rw [← mob_all hb he,stencil,stencil]
  refine sum_congr rfl fun d hd => ?_
  have hh := mem_Icc.mp hd
  have hc : t.Coprime d := ht.coprime_iff_not_dvd.mpr
    (fun hu => (hh.2.trans_lt hx).not_ge (Nat.le_of_dvd hh.1 hu))
  have ha : d ∣ b*t ↔ d ∣ b := ⟨fun hu => hc.symm.dvd_of_dvd_mul_right hu,
    fun hu => dvd_mul_of_dvd_left hu t⟩
  simp only [divides,ha]

lemma mob_support (hp : 1 < p) (hn : ¬ p.Prime) (hv : stencil E mob p ≠ 0)
    (hq : q ∈ p.primeFactors) : q ≤ E ∨ E*q < p := by
  obtain ⟨ht,hd,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨b,hb⟩ := hd
  rw [mul_comm] at hb
  have hh : 1 < b := by
    by_contra! h
    interval_cases b
    · simp at hb;omega
    · simp at hb;exact hn (hb.symm ▸ ht)
  by_cases he : q ≤ E
  · exact .inl he
  right
  by_contra! hu
  rw [hb] at hu hv
  have h1 := le_of_mul_le_mul_right hu ht.pos
  exact hv (mob_exclude hh h1 ht (lt_of_not_ge he))

lemma pool_removed (hy : 10 ≤ y) (hp : p ∈ ProductBox.pool y)
    (hl : y^22 ≤ E) (hu : E ≤ y^42) : stencil E mob p = 0 := by
  obtain ⟨r,s,t,hv,rfl⟩ := ProductBox.in_pool.mp hp
  obtain ⟨hr,_,hr'⟩ := ProductBox.in_slice.mp hv.1
  obtain ⟨hs,_,hs'⟩ := ProductBox.in_slice.mp hv.2.1
  have hh := (ProductBox.part_steps hy hv).2.2.2
  refine mob_exclude (hr.one_lt.trans_le (Nat.le_mul_of_pos_right _ hs.pos)) ?_
    (ProductBox.t_prime hv) (hu.trans_lt hh)
  refine (Nat.mul_le_mul hr' hs').trans ?_
  rw [← pow_add]
  exact hl

lemma pool_cut (hy : 10 ≤ y) (h : ProductBox.corridor y n) :
    y^22 ≤ powerAt n (3/8) ∧ powerAt n (3/8) ≤ y^42 := by
  have hl : (1:ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have ha : (y:ℝ)^64 ≤ n := by exact_mod_cast ProductBox.room_lower h
  have hb : (n:ℝ) ≤ (y:ℝ)^66 := by exact_mod_cast ProductBox.room_upper hy h
  constructor
  · apply Nat.le_floor
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) ha (by norm_num : (0:ℝ) ≤ 3/8))
    rw [Nat.cast_pow,← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg y)]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  apply Nat.floor_le_of_le
  refine le_trans (Real.rpow_le_rpow (Nat.cast_nonneg n) hb (by norm_num : (0:ℝ) ≤ 3/8)) ?_
  rw [Nat.cast_pow,← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg y)]
  exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)

theorem old_pair_erased (hy : 10 ≤ y) (hp : p ∈ ProductBox.picked y n) :
    stencil (powerAt n (3/8)) mob p = 0 ∧
      stencil (powerAt n (3/8)) mob (n-p) = 0 := by
  obtain ⟨h1,h2,_,h3,_⟩ := ProductBox.pair_info hy hp
  obtain ⟨hl,hu⟩ := pool_cut hy h3
  exact ⟨pool_removed hy h1 hl hu,pool_removed hy h2 hl hu⟩

#print axioms mob_rule
#print axioms mob_all
#print axioms mob_exclude
#print axioms mob_support
#print axioms pool_removed
#print axioms pool_cut
#print axioms old_pair_erased

end ZwsAudit.PrimeMark
end
