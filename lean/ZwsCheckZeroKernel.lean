import ZwsCheckZeroPackets

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def combine (Q : ℕ) (F : ℕ → ℝ) :=
  ∑ q ∈ Icc 1 Q, coeff q * ∑ d ∈ q.divisors, F d
def bit (n p d : ℕ) : ℝ := if p.Coprime n ∧ d ∣ p then 1 else 0
def atom (n p d : ℕ) := mob d * d * bit n p d
def model (n Q p : ℕ) := combine Q (atom n p)

theorem div_range (h : q ∈ Icc 1 Q) : q.divisors ⊆ Icc 1 Q := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp h
  intro d hd
  exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
    (Nat.le_of_dvd h1 (Nat.dvd_of_mem_divisors hd)).trans h2⟩

theorem combine_bound (hK : 0 ≤ K) (h : ∀ d ∈ Icc 1 Q, |F d| ≤ K) :
    |combine Q F| ≤ Q * ((Q:ℝ)*K) := by
  have hc : ((Icc 1 Q).card:ℝ) = Q := by simp
  refine (abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs => lhs; rw [← hc]
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun q hq => ?_
  rw [abs_mul,abs_of_nonneg (coeff_nonneg _)]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (coeff_le q))
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine (sum_le_sum fun d hd => h d (div_range hq hd)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hK
  exact (Nat.cast_le.mpr (card_le_card (div_range hq))).trans hc.le

theorem atom_bound (n p d : ℕ) : |atom n p d| ≤ d := by
  simp only [atom,bit]
  split
  · rw [mul_one,abs_mul,Nat.abs_cast]
    exact mul_le_of_le_one_left (by positivity) (mob_le d)
  simp

theorem model_bound (n Q p : ℕ) : |model n Q p| ≤ (Q:ℝ)^3 := by
  unfold model
  have hu : 0 ≤ (Q:ℝ) := by positivity
  refine (combine_bound hu (Q:=Q) (F:=atom n p) fun d hd =>
    (atom_bound n p d).trans (Nat.cast_le.mpr (mem_Icc.mp hd).2)).trans ?_
  exact le_of_eq (by ring)

theorem model_off (Q : ℕ) (h : ¬p.Coprime n) : model n Q p = 0 := by
  simp [model,combine,atom,bit,h]

theorem combine_sub (Q : ℕ) (F G : ℕ → ℝ) :
    combine Q F - combine Q G = combine Q (fun d => F d - G d) := by
  simp only [combine,sum_sub_distrib,mul_sub]

theorem combine_smul (Q : ℕ) (x : ℝ) (F : ℕ → ℝ) :
    x * combine Q F = combine Q (fun d => x * F d) := by
  simp only [combine,mul_sum]
  exact sum_congr rfl fun q _ => sum_congr rfl fun d _ => by ring

theorem combine_sum (Q : ℕ) (S : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ S, combine Q (f p)) = combine Q (fun d => ∑ p ∈ S, f p d) := by
  unfold combine
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_sum,sum_comm]

theorem model_sum (n Q : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ) :
    (∑ p ∈ S, w p * model n Q (f p)) =
      combine Q (fun d => mob d * d * ∑ p ∈ S, w p * bit n (f p) d) := by
  simp only [model,combine_smul]
  rw [combine_sum]
  apply congrArg (combine Q)
  funext d
  simp only [atom,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

#print axioms model_bound
#print axioms model_sum

end ZwsAudit.Zero
end
