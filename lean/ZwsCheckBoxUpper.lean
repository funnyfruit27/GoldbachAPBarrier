import ZwsCheckBoxDiagonal
import ZwsCheckBoxCompare
import ZwsCheckCapDenominator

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

def selected (n a : ℕ) (lo hi : ι → ℕ) :=
  (tuples lo hi).filter (fun zf => a < n-val zf ∧ (n-val zf).Prime)

def count (n a : ℕ) (lo hi : ι → ℕ) :=
  ∑ zf ∈ selected n a lo hi, logs zf

def reflected (n a : ℕ) (lo hi : ι → ℕ) :=
  ∑ zf ∈ selected n a lo hi, logs zf * logWeight (n-val zf)

theorem reflected_le (n a : ℕ) (lo hi : ι → ℕ) :
    reflected n a lo hi ≤ count n a lo hi * Real.log n := by
  rw [reflected,count,sum_mul]
  refine sum_le_sum fun zf hz => mul_le_mul_of_nonneg_left ?_ (logs_nn _)
  exact Real.log_le_log (by exact_mod_cast (mem_filter.mp hz).2.2.pos)
    (Nat.cast_le.mpr (Nat.sub_le _ _))

theorem majorize (h : Room n Z W) (hu : ∀ q ∈ W, q ≤ Z) (ha : Z ≤ a) (lo hi : ι → ℕ) :
    count n a lo hi * height n 1 Z W ^ 2 ≤ total n Z W lo hi := by
  rw [count,sum_mul,total]
  have hs : selected n a lo hi ⊆ tuples lo hi := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun zf _ _ =>
    mul_nonneg (logs_nn _) (major_pos _ _ _ _ _))
  refine le_of_eq (sum_congr rfl fun zf hz => ?_)
  obtain ⟨_,ha',hp⟩ := mem_filter.mp hz
  have hg : ∀ q : ℕ, q.Prime → q ≤ Z → ¬q ∣ n-val zf := by
    intro q hq hq' hd
    exact (hq'.trans_lt (ha.trans_lt ha')).ne (((Nat.dvd_prime hp).mp hd).resolve_left hq.ne_one)
  have hw : survives W (n-val zf) := fun q hq => hg q (h.warm q hq) (hu q hq)
  rw [exact_height hw (r:=1) (fun q hq hq' _ => hg q hq hq')]

theorem box_sieve (h : Room n Z W) (hu : ∀ q ∈ W, q ≤ Z) (ha : Z ≤ a) (hz : 1 ≤ Z)
    (he : 0 < ε) (hf : Far ε lo) (hK : 0 < K) (g : GoodSingle K) (hs : Fits n lo hi) :
    count n a lo hi ≤ size lo hi * (1+ε)^Fintype.card ι *
      Sieve.density (localMass n) W / height n 1 Z W + Cap.errors n Z W (loss n K ι) := by
  have h1 : 1 ≤ height n 1 Z W := pool_pos _ hz
  have h2 := one_le_pow₀ h1 (n:=2)
  have h3 : 0 ≤ Cap.errors n Z W (loss n K ι) := by
    have := loss_nn n hK.le ι
    unfold Cap.errors expense
    positivity
  have h4 := zero_lt_one.trans_le h1
  have h5 := (abs_le.mp (compare h hK g hs)).2
  rw [← mul_le_mul_iff_left₀ (pow_pos h4 2),add_mul]
  refine ((majorize h hu ha lo hi).trans (sub_le_iff_le_add'.mp h5)).trans
    (add_le_add ?_ (le_mul_of_one_le_right h3 h2))
  have hx := sum_le_sum (s:=tuples lo hi) (fun zf hzf =>
    mul_le_mul_of_nonneg_left (domination h he hf hzf) (logs_nn zf))
  rw [← sum_mul] at hx
  refine hx.trans (le_of_eq ?_)
  rw [size]
  field_simp

#print axioms box_sieve

end ZwsAudit.Box
end
