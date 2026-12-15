import ZwsCheckZeroCount
import ZwsCheckZeroMask

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def places (n a b e d : ℕ) :=
  (Ioc a b).filter fun p => p.Coprime n ∧ e ∣ n-p ∧ d ∣ p
def placesRaw (n a b e d : ℕ) :=
  (Ioc a b).filter fun p => e ∣ n-p ∧ d ∣ p
def density (n a b e : ℕ) : ℝ := expected a b / (e:ℝ) * ((n.totient:ℝ)/n)

theorem places_identity (hn : 1 ≤ n) (hd : d.Coprime n) (a b e : ℕ) :
    ((places n a b e d).card:ℝ) =
      ∑ k ∈ n.divisors, mob k * (placesRaw n a b e (d*k)).card := by
  simp only [places,placesRaw,← sum_boole]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have hh (k) (hk : k ∈ n.divisors) : d*k ∣ p ↔ d ∣ p ∧ k ∣ p := by
    have hc := hd.of_dvd_right (Nat.dvd_of_mem_divisors hk)
    exact ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_left _ _) h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases h : e ∣ n-p ∧ d ∣ p
  · simp only [h.1,h.2,and_true,true_and]
    rw [← sieve_mask hn]
    refine sum_congr rfl fun k hk => ?_
    simp only [hh k hk,h.2,true_and,mul_ite,mul_one,mul_zero]
  have hx (k) (hk : k ∈ n.divisors) : ¬ (e ∣ n-p ∧ d*k ∣ p) :=
    fun z => h ⟨z.1,((hh k hk).mp z.2).1⟩
  rw [ite_eq_right (show ¬ (p.Coprime n ∧ e ∣ n-p ∧ d ∣ p) from fun z => h z.2)]
  exact (sum_eq_zero (fun k hk => by rw [ite_eq_right (hx k hk),mul_zero])).symm

theorem raw_expected (n a b e d : ℕ) :
    (∑ k ∈ n.divisors, mob k * (expected a b / ((e:ℝ)*(d*k)))) =
      density n a b e / d := by
  rw [density,← totient_mask,mul_sum,sum_div]
  apply sum_congr rfl
  intro k _
  simp only [invMob,div_eq_mul_inv,mul_inv_rev]
  ring

theorem places_good (hw : Window n a b) (he : 1 ≤ e) (hc : e.Coprime n)
    (hd : 1 ≤ d) (hu : d.Coprime (n*e)) :
    |((places n a b e d).card:ℝ) - density n a b e / d| ≤
      (n.divisors.card:ℝ) * 2 := by
  obtain ⟨h1,h2⟩ := Nat.coprime_mul_iff_right.mp hu
  have hn : 1 ≤ n := by have := hw.large; omega
  rw [places_identity hn h1,← raw_expected,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun k hk => ?_
  have hf := Nat.pos_of_mem_divisors hk
  have hg := hc.of_dvd_right (Nat.dvd_of_mem_divisors hk)
  have hh := count_crt he (Nat.mul_pos hd hf)
    (Nat.coprime_mul_iff_right.mpr ⟨h2.symm,hg⟩) hw.sorted hw.ab.2.2
  rw [Nat.cast_mul] at hh
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul (mob_le k) hh (abs_nonneg _) zero_le_one).trans (by simp)

theorem places_bad (hw : Window n a b) (hu : ¬d.Coprime (n*e)) :
    places n a b e d = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hi,hc,hf,hd⟩ := mem_filter.mp hp
  have he : p.Coprime (n-p) := (Nat.coprime_sub_self_right
    ((mem_Ioc.mp hi).2.trans hw.ab.2.2)).mpr hc
  exact hu (Nat.coprime_mul_iff_right.mpr ⟨hc.of_dvd_left hd,
    (he.of_dvd_right hf).of_dvd_left hd⟩)

#print axioms places_identity
#print axioms places_good
#print axioms places_bad

end ZwsAudit.Zero
end
