import ZwsCheckBoxDiff
import ZwsCheckBoxSupport

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Box
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

variable {lo hi : ι → ℕ}

def total (n Z : ℕ) (W : Finset ℕ) (lo hi : ι → ℕ) :=
  ∑ zf ∈ tuples lo hi, logs zf * Cap.major n 1 Z W (flag (n-val zf))

def proxy (n Z : ℕ) (W : Finset ℕ) (lo hi : ι → ℕ) :=
  ∑ zf ∈ tuples lo hi, logs zf * principal n Z W (n*val zf)

theorem compare (h : Room n Z W) (hK : 0 < K) (g : GoodSingle K) (hs : Fits n lo hi) :
    |total n Z W lo hi - proxy n Z W lo hi| ≤ Cap.errors n Z W (loss n K ι) := by
  let I := allowed n 1 Z W
  let dif (zf : ι → ℕ) (S T : Finset ℕ) :=
    logs zf * (envelope n W S T (flag (n-val zf)) - envelope n W S T (localMass (n*val zf)))
  have he : total n Z W lo hi - proxy n Z W lo hi =
      ∑ S ∈ I, ∑ T ∈ I, ∑ zf ∈ tuples lo hi, dif zf S T := by
    simp only [total,proxy,binary_major,principal,← sum_sub_distrib,← mul_sub,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  have bound (S : Finset ℕ) (hs' : S ∈ I) (T : Finset ℕ) (ht : T ∈ I) :
      |∑ zf ∈ tuples lo hi, dif zf S T| ≤ expense n W (loss n K ι) := by
    obtain ⟨hp,hc,hm,_⟩ := legal h hs' ht
    exact (difference hc hp hK g h.large hs hm (atomA n W S T) (atomB n W S T)).trans
      (mul_le_mul_of_nonneg_right (size_bound h.ev h.price hp hm subset_union_left S T)
        (loss_nn _ hK.le ι))
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun S hs' =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum (bound S hs')))).trans ?_)
  have h2 : I.card ≤ Z := basis_size _ _
  have h3 : 0 ≤ expense n W (loss n K ι) := by
    have := loss_nn n hK.le ι
    unfold expense
    positivity
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc,← pow_two,Cap.errors]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr h2) 2) h3

#print axioms compare

end ZwsAudit.Box
end
