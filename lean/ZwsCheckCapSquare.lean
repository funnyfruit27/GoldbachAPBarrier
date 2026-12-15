import ZwsCheckCapSetup

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

def height (n r Z : ℕ) (W : Finset ℕ) := poolSum (n*r*modulus W) Z

def major (n r Z : ℕ) (W : Finset ℕ) (X : ℕ → ℝ) :=
  Sieve.density X W * (∑ S ∈ allowed n r Z W, probe n S X)^2

def errors (n Z : ℕ) (W : Finset ℕ) (K : ℝ) := (Z:ℝ)^2 * expense n W K

theorem major_identity (n a b r Z : ℕ) (W : Finset ℕ) :
    raw n a b r (major n r Z W) =
      ∑ S ∈ allowed n r Z W, ∑ T ∈ allowed n r Z W, sumAt n a b r W S T := by
  simp only [sumAt,raw,major,pow_two,Finset.sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  refine sum_congr rfl fun T _ => ?_
  ring

theorem major_upper (h : Admits n a b r Z W K) :
    raw n a b r (major n r Z W) ≤
      main n a b r W * height n r Z W + errors n Z W K := by
  rw [major_identity]
  refine (sum_le_sum (fun S hs => sum_le_sum (fun T ht => cell_upper h hs ht))).trans ?_
  let I := allowed n r Z W
  have h1 : (∑ S ∈ I, ∑ T ∈ I, if S = T then main n a b r W * weightAt S else 0) =
      main n a b r W * height n r Z W := by
    change _ = main n a b r W * ∑ S ∈ I, weightAt S
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    simp [hS]
  have h2 : I.card ≤ Z := basis_size _ _
  have h3 : 0 ≤ expense n W K := by have := h.cost;unfold expense;positivity
  simp only [sum_add_distrib]
  rw [h1]
  refine add_le_add_right ?_ _
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc,← pow_two,errors]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr h2) 2) h3

theorem major_pos (n r Z : ℕ) (W : Finset ℕ) (m : ℕ) :
    0 ≤ major n r Z W (flag m) := by
  rw [major,mass_flag]
  exact mul_nonneg (by split <;> norm_num) (sq_nonneg _)

theorem exact_height (hm : survives W m)
    (he : ∀ p : ℕ, p.Prime → p ≤ Z → ¬ p ∣ r → ¬p ∣ m) (n : ℕ) :
    major n r Z W (flag m) = height n r Z W ^ 2 := by
  rw [major,mass_flag,ite_eq_left hm,one_mul]
  congr 1
  refine sum_congr rfl (fun S hs => ?_)
  obtain ⟨hp,hn,hr,_,hd⟩ := allowed_legal hs
  refine prod_congr rfl fun p h => ?_
  have h1 : p ≤ Z := (Nat.le_of_dvd (mod_pos hp)
    (dvd_prod_of_mem (fun i => i) h)).trans hd
  rw [mass_prime n (hp p h),ite_eq_right (hn p h),flag,
    ite_eq_right (he p (hp p h) h1 (hr p h)),sub_zero]

#print axioms major_upper
#print axioms exact_height

end ZwsAudit.Cap
end
