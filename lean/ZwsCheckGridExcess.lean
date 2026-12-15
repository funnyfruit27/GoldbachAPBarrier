import ZwsCheckGridPower

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Grid
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap ZwsAudit.Box
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

variable {f g z : Fin k → ℕ} {D₀ : ℝ}


def tag (D₀ : ℝ) (m : ℕ) : Multiset ℕ := hist D₀ m
def classes (n : ℕ) (D₀ : ℝ) := (Icc 1 n).image (tag D₀)
def pool (n : ℕ) (D₀ : ℝ) (v : Multiset ℕ) :=
  (Icc 1 n).filter (fun m => tag D₀ m = v)
def source (n : ℕ) (D₀ X : ℝ) (v : Multiset ℕ) :=
  ∑ m ∈ (pool n D₀ v).filter (domain n X), theta (n-m)
def gap (n : ℕ) (D₀ X C : ℝ) (v : Multiset ℕ) :=
  source n D₀ X v - ((pool n D₀ v).card:ℝ)*(sigma n*C)
def excess (n : ℕ) (D₀ X C : ℝ) :=
  ∑ v ∈ classes n D₀, max (gap n D₀ X C v) 0

theorem profile_price {X₀ : ℝ} (h : Transfer n D₀ δ c (domain n X₀))
    (w₀ : Multiset ℕ → ℝ) (hw : ∀ u, 0 ≤ w₀ u ∧ w₀ u ≤ 1) :
    (∑ v ∈ classes n D₀, w₀ v * gap n D₀ X₀ c v) ≤ (n:ℝ)^(1-δ) := by
  let G := w₀ ∘ tag D₀
  let A := (Icc 1 n).filter (domain n X₀)
  have hh : controls n D₀ A G G := by
    refine ⟨fun m _ => hw _,fun _ => (hw _).1,fun m _ r _ hr => ?_⟩
    have ht : tag D₀ m = tag D₀ r := Multiset.coe_eq_coe.mpr hr
    exact le_of_eq (congrArg w₀ ht)
  have hs := h A G G (fun m hm => (mem_filter.mp hm).2) hh
  have ha (v : Multiset ℕ) : w₀ v * gap n D₀ X₀ c v =
      (∑ m ∈ A with tag D₀ m = v, G m * theta (n-m)) -
      (∑ m ∈ Icc 1 n with tag D₀ m = v, G m) * (sigma n*c) := by
    rw [gap,mul_sub,source,mul_sum,← mul_assoc]
    congr 1
    · have he : (pool n D₀ v).filter (domain n X₀) = A.filter (fun m => tag D₀ m = v) := by
        ext m; simp only [A,pool,mem_filter];tauto
      rw [he]
      exact sum_congr rfl fun m hm => by rw [show G m = _ from congrArg w₀ (mem_filter.mp hm).2]
    rw [mul_comm (w₀ v),← nsmul_eq_mul,← sum_const]
    congr 1
    exact sum_congr rfl fun m hm => (congrArg w₀ (mem_filter.mp hm).2).symm
  have hA : ∀ m ∈ A, tag D₀ m ∈ classes n D₀ :=
    fun _ hm => mem_image_of_mem _ (mem_filter.mp hm).1
  have hB : ∀ m ∈ Icc 1 n, tag D₀ m ∈ classes n D₀ :=
    fun _ hm => mem_image_of_mem _ hm
  rw [sum_congr rfl (fun v _ => ha v),sum_sub_distrib,← sum_mul,
      sum_fiberwise_of_maps_to hA (fun m => G m * theta (n-m)),sum_fiberwise_of_maps_to hB G]
  linarith only [hs]

theorem total_excess {X₀ : ℝ} (h : Transfer n D₀ δ c (domain n X₀)) :
    excess n D₀ X₀ c ≤ (n:ℝ)^(1-δ) := by
  let G := fun v => if 0 < gap n D₀ X₀ c v then (1:ℝ) else 0
  refine le_trans (le_of_eq ?_) (profile_price h G (by intro v;unfold G;split <;> norm_num))
  refine sum_congr rfl fun v _ => ?_
  unfold G
  split
  next hv => rw [max_eq_left hv.le,one_mul]
  next hv => rw [max_eq_right (le_of_not_gt hv),zero_mul]

#print axioms profile_price
#print axioms total_excess

end ZwsAudit.Grid
end
