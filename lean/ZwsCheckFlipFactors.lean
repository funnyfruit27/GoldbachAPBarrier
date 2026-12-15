import ZwsCheckFlipTransfer
import ZwsCheckHingeTriples

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Flip
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ}

open ZwsAudit.Hinge

theorem many_primes (hm : 1 < m) (hs : Squarefree m) (hp : ¬m.Prime)
    (hr : ¬(rest m).Prime) : 3 ≤ m.primeFactors.card := by
  have ht := top_mem hm
  let F := m.primeFactors.erase (topFactor m)
  have he : ∏ q ∈ F, q = rest m := by
    refine Nat.eq_of_mul_eq_mul_right (top_prime hm).pos ?_
    rw [rest_mul hm]
    exact (prod_erase_mul _ (fun q => q) ht).trans (Nat.prod_primeFactors_of_squarefree hs)
  have hn : F.Nonempty := by
    by_contra h
    have hu := rest_large hm hp
    rw [not_nonempty_iff_eq_empty.mp h,prod_empty] at he
    omega
  have hc : F.card ≠ 1 := by
    intro h
    obtain ⟨q,hq⟩ := card_eq_one.mp h
    have hq' : q ∈ F := by simp [hq]
    rw [hq,prod_singleton] at he
    exact hr (he ▸ Nat.prime_of_mem_primeFactors (mem_erase.mp hq').2)
  have h1 : F.card = m.primeFactors.card - 1 := card_erase_of_mem ht
  have h2 := card_pos.mpr hn
  omega

theorem smaller (hm : 1 < m) (hr : (rest m).Prime) :
    rest m ≤ topFactor m := by
  have hd : rest m ∣ m := ⟨_,(rest_mul hm).symm⟩
  exact le_top (Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩)

theorem semiprime_bound (hm : 1 < m) (hr : (rest m).Prime) (hn : m ≤ n) :
    (rest m:ℝ) ≤ (n:ℝ)^(1/2:ℝ) := by
  have h0 := Nat.mul_le_mul_left (rest m) (smaller hm hr)
  rw [rest_mul hm] at h0
  rw [← Real.sqrt_eq_rpow,Real.le_sqrt (by positivity) (by positivity),sq]
  exact_mod_cast h0.trans hn

theorem nonnegative_spline (hxy : band x y) (hu : 0 ≤ H) :
    0 ≤ spline x y H := by
  rw [spline_pos_side hxy.2.1.le (hxy.2.2.trans (by norm_num)) hu,sub_nonneg,
    cap2,cap2,Hinge.ramp,Hinge.ramp]
  have hh := hxy.2.1.le
  gcongr

theorem short_mark (hxy : band x y) (hl : 0 < Real.log n) (hr : r.Prime) :
    mark n (spline x y) r ≤ (y-x)*(x+y) := by
  have hx := hxy.1
  have hy := hxy.2.2
  have hh := hxy.2.1
  rw [mark,hr.divisors,sum_pair hr.one_lt.ne,Zero.mob1,one_mul,Zero.mobp hr,
    show coordinate n 1 = 0 by simp [coordinate],spline_linear hh.le (by linarith) le_rfl
      (by linarith)]
  linarith only [nonnegative_spline hxy (coordinate_nonneg hl hr.pos)]

#print axioms many_primes
#print axioms semiprime_bound
#print axioms short_mark

end ZwsAudit.Flip
end
