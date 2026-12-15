import ZwsCheckSieveAtoms

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {P F : Finset ℕ} {b : ℕ → Fin h} {W : Finset (Finset ℕ)} {w : ℕ → ℝ}

def flag (t q : ℕ) : ℝ := if q ∣ t then 1 else 0
def survives (P : Finset ℕ) (t : ℕ) : Prop := ∀ q ∈ P, ¬ q ∣ t
def sifted (n : ℕ) (F P : Finset ℕ) := F.filter (fun p => survives P (n-p))
def AP (n : ℕ) (F : Finset ℕ) (w : ℕ → ℝ) (q : ℕ) :=
  ∑ p ∈ F.filter (fun p => q ∣ n-p), w p
def sift (n : ℕ) (F P : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ p ∈ sifted n F P, w p
def approx (n : ℕ) (F : Finset ℕ) (W : Finset (Finset ℕ)) (w : ℕ → ℝ) :=
  ∑ D ∈ W, (-1:ℝ)^D.card * AP n F w (modulus D)

theorem flag_bounds (t q : ℕ) : 0 ≤ flag t q ∧ flag t q ≤ 1 := by
  unfold flag
  split <;> norm_num

theorem flag_mod (t : ℕ) (hP : ∀ q ∈ P, Nat.Prime q) :
    ∏ q ∈ P, flag t q = flag t (modulus P) := by
  unfold flag
  by_cases hu : modulus P ∣ t
  · rw [ite_eq_left hu]
    exact prod_eq_one fun q hq => ite_eq_left ((mod_dvd hP).mp hu q hq)
  rw [ite_eq_right hu]
  obtain ⟨q,hq,hv⟩ : ∃ q ∈ P, ¬q ∣ t := by
    have hv : ¬ ∀ q ∈ P, q ∣ t := mt (mod_dvd hP).mpr hu
    push Not at hv
    exact hv
  exact prod_eq_zero hq (ite_eq_right hv)

theorem mass_flag (t : ℕ) (P : Finset ℕ) :
    density (flag t) P = if survives P t then 1 else 0 := by
  unfold density
  split
  next h => exact prod_eq_one fun q hq => by rw [flag, ite_eq_right (h q hq), sub_zero]
  next h =>
    unfold survives at h
    push Not at h
    obtain ⟨q,hq,hv⟩ := h
    exact prod_eq_zero hq (by rw [flag, ite_eq_left hv, sub_self])

theorem sift_expand (n : ℕ) (F P : Finset ℕ) (w : ℕ → ℝ) :
    sift n F P w = ∑ p ∈ F, w p * density (flag (n-p)) P := by
  unfold sift sifted
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [mass_flag]
  split <;> simp

theorem approx_expand (n : ℕ) (F : Finset ℕ) (w : ℕ → ℝ)
    (hW : ∀ D ∈ W, ∀ p ∈ D, Nat.Prime p) :
    approx n F W w = ∑ p ∈ F, w p * alt W (flag (n-p)) := by
  unfold approx AP alt
  simp only [mul_sum]
  rw [sum_comm (s := F)]
  refine sum_congr rfl fun D hD => ?_
  rw [← mul_sum, sum_filter, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [flag_mod _ (hW D hD), flag]
  split <;> ring

#print axioms flag_mod
#print axioms sift_expand
#print axioms approx_expand

end ZwsAudit.Sieve
end
