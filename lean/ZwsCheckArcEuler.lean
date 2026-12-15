import ZwsCheckEuler

noncomputable section
open SpectralChen Finset Filter LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Arc
open ZwsAudit.Windows
variable {N X m n p q j r A M J Y : ℕ} {t x y : ℝ}

/- Absolute Ramanujan mass is uniformly comparable with the target
singular series at each individual even n. -/

def ram (n q : ℕ) : ℝ := |singularTermBinary q n|
def massSum (n : ℕ) := ∑' q : ℕ, ram n q

theorem ram_nonneg (n q : ℕ) : 0 ≤ ram n q := abs_nonneg _
theorem ram_sum (h : 1 ≤ n) : Summable (ram n) := summable_abs_singularTermBinary h

theorem abs_product (h : 1 ≤ n) :
    HasProd (fun p : Nat.Primes => 1 + ram n p) (massSum n) := by
  have h₀ : ram n 0 = 0 := by simp [ram]
  have h₁ : ram n 1 = 1 := by simp [ram]
  have w := tsum_eq_tprod_prime_one_add h₀ h₁
    (fun a => by rw [ram,ram,ram,singularTermBinary_mul_coprime a,abs_mul])
    (fun hp hk => by rw [ram,singularTermBinary_prime_pow_eq_zero hp hk,abs_zero])
    (by simpa [ram] using summable_abs_singularTermBinary h)
  rw [massSum,w.2]
  exact w.1.hasProd

theorem prime_twin : HasProd (fun p : Nat.Primes => twin p) primeProduct := by
  have h : Function.mulSupport twin ⊆ {p : ℕ | p.Prime} := by
    intro p v
    by_contra g
    change ¬p.Prime at g
    exact v (by simp [twin,g])
  rw [←product_eq]
  exact (hasProd_subtype_iff_of_mulSupport_subset h).mpr twin_converges.hasProd

theorem abslocal (e : Even n) (hp : p.Prime) :
    (1 + ram n p)*twin p ^ 2 ≤ 1 + singularTermBinary p n := by
  rw [ram,singularTermBinary_prime hp]
  have d : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have o : 0 < (p:ℝ)-1 := by linarith
  by_cases w : p∣n
  · simp only [w,ite_true,abs_of_pos (one_div_pos.mpr o)]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (twin_bounds p).1 (twin_bounds p).2)
  · have f : 2 < p := lt_of_le_of_ne hp.two_le (by
      rintro rfl
      exact w (even_iff_two_dvd.mp e))
    have a : 0 ≤ 1-1/((p:ℝ)-1)^2 := by simpa [twin,hp,f] using (twin_bounds p).1
    simp only [w,ite_false,abs_neg,abs_of_pos (one_div_pos.mpr (pow_pos o 2)),
      twin,hp,f,and_self,ite_true,← sub_eq_add_neg]
    rw [sq (1-1/((p:ℝ)-1)^2),← mul_assoc]
    exact mul_le_of_le_one_left a (by nlinarith [sq_nonneg (1 / ((p:ℝ)-1)^2)])

theorem absolute_mass (h : 1 ≤ n) (e : Even n) :
    massSum n ≤ 4 * singularSeries n := by
  have v := goldbachBinarySingularSeries_eq_tprod h
  have w : HasProd (fun p : Nat.Primes => 1 + singularTermBinary p n) (singularSeries n) := by
    rw [← same_series h e,v.2]
    exact v.1.hasProd
  have z := (abs_product h).mul (prime_twin.pow 2)
  have y : massSum n * primeProduct^2 ≤ singularSeries n :=
    le_of_tendsto_of_tendsto' z w (fun s => Finset.prod_le_prod₀ (fun (i : Nat.Primes) _ =>
      mul_nonneg (add_nonneg zero_le_one (ram_nonneg n i)) (sq_nonneg _))
        (fun i _ => abslocal e i.2))
  have u : 0 ≤ massSum n := tsum_nonneg (ram_nonneg n)
  have p := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) primeProduct_lower 2) u
  linarith only [p,y]

theorem ram_square (v : ¬Squarefree q) (n : ℕ) : ram n q = 0 := by
  simp [ram,singularTermBinary,ArithmeticFunction.moebius_eq_zero_of_not_squarefree v]

theorem ram_dvd_le (n : ℕ) (h : p ∣ q) :
    ram n q ≤ ram n p * ram n (q/p) := by
  by_cases t : Squarefree q
  · have c : p.Coprime (q/p) := Nat.coprime_of_squarefree_mul
      (by rwa [Nat.mul_div_cancel' h])
    have z := singularTermBinary_mul_coprime c n
    rw [Nat.mul_div_cancel' h] at z
    rw [ram,ram,ram,z,abs_mul]
  · rw [ram_square t]
    exact mul_nonneg (ram_nonneg ..) (ram_nonneg ..)

#print axioms absolute_mass
#print axioms ram_dvd_le

end ZwsAudit.Arc
end
