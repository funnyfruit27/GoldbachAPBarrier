import ZwsCheckBoxOne

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Box
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

variable {lo hi zf : ι → ℕ}

def tuples (lo hi : ι → ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset (fun i => samples (lo i) (hi i))

def val (zf : ι → ℕ) := ∏ i, zf i

def logs (zf : ι → ℕ) := ∏ i, logWeight (zf i)

def size (lo hi : ι → ℕ) := ∑ zf ∈ tuples lo hi, logs zf

def joint (lo hi : ι → ℕ) (χ : DirichletCharacter ℂ q) :=
  ∑ zf ∈ tuples lo hi, χ (val zf : ZMod q) * (logs zf : ℂ)

structure Fits (n : ℕ) (lo hi : ι → ℕ) : Prop where
  start : ∀ i, 2 ≤ lo i
  sorted : ∀ i, lo i ≤ hi i
  stop : ∀ i, hi i ≤ n
  below : val hi ≤ n

theorem in_tuples :
    zf ∈ tuples lo hi ↔ ∀ i, lo i < zf i ∧ zf i ≤ hi i ∧ (zf i).Prime := by
  simp only [tuples,Fintype.mem_piFinset,samples,mem_filter,mem_Ioc,and_assoc]

theorem val_le (h : Fits n lo hi) (hs : zf ∈ tuples lo hi) : val zf ≤ n :=
  le_trans (Finset.prod_le_prod (fun i _ => (in_tuples.mp hs i).2.1)) h.below

theorem val_pos (hs : zf ∈ tuples lo hi) : 0 < val zf :=
  prod_pos fun i _ => (in_tuples.mp hs i).2.2.pos

theorem logs_nn (zf : ι → ℕ) : 0 ≤ logs zf :=
  prod_nonneg (fun _ _ => Real.log_natCast_nonneg _)

theorem size_nn (lo hi : ι → ℕ) : 0 ≤ size lo hi := sum_nonneg fun _ _ => logs_nn _

theorem size_eq (lo hi : ι → ℕ) :
    size lo hi = ∏ i, ∑ p ∈ samples (lo i) (hi i), logWeight p := by
  rw [size,tuples,Finset.prod_univ_sum]
  rfl

theorem joint_eq (lo hi : ι → ℕ) (χ : DirichletCharacter ℂ q) :
    joint lo hi χ = ∏ i, oneSum χ (lo i) (hi i) := by
  unfold joint tuples oneSum
  rw [Finset.prod_univ_sum]
  refine sum_congr rfl fun zf _ => ?_
  rw [prod_mul_distrib,val,logs,Nat.cast_prod,map_prod,Complex.ofReal_prod]

def loss (n : ℕ) (K : ℝ) (ι : Type) [Fintype ι] :=
  Real.sqrt n * (K * Real.log n^2)^(Fintype.card ι)

theorem loss_nn (n : ℕ) (hK : 0 ≤ K) (ι : Type) [Fintype ι] :
    0 ≤ loss n K ι := by unfold loss;positivity

theorem joint_bound [NeZero q] (hK : 0 < K) (h : GoodSingle K) (hn : 1 ≤ Real.log n)
    (hs : Fits n lo hi) (hq : q ≤ n) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ‖joint lo hi χ‖ ≤ loss n K ι := by
  rw [joint_eq,norm_prod]
  refine le_trans (Finset.prod_le_prod₀ (fun i _ => norm_nonneg (oneSum χ (lo i) (hi i))) (fun i _ =>
    h hn (hs.start i) (hs.sorted i) (hs.stop i) hq χ hχ)) ?_
  rw [prod_mul_distrib,prod_const,card_univ,← Real.sqrt_prod _ (fun i _ => Nat.cast_nonneg (hi i)),
    ← Nat.cast_prod,loss]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr hs.below)) (by positivity)

#print axioms size_eq
#print axioms joint_eq
#print axioms joint_bound

end ZwsAudit.Box
end
