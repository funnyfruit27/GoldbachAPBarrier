import ZwsCheckSieveBlock

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

def budget (m : ℕ) : ℝ := Real.exp 32 / 2^(2*m)

theorem half_progression (h : ℕ) : ∑ j ∈ range h, (1/2:ℝ)^j ≤ 2 := by
  have eq : (∑ j ∈ range h, (1/2:ℝ)^j) * ((1/2:ℝ)-1) = (1/2:ℝ)^h-1 :=
    geom_sum_mul _ _
  have hp : 0 ≤ (1/2:ℝ)^h := by positivity
  linarith

theorem block_factor (m h : ℕ) :
    ∑ j : Fin h, Real.exp 32 / 2^(2*(m+j.val)+1) ≤ budget m := by
  have hb : 0 < budget m := by unfold budget; positivity
  calc
    _ ≤ ∑ j : Fin h, budget m / 2 * (1/2:ℝ)^j.val := by
      refine sum_le_sum fun j _ => ?_
      calc
        _ ≤ Real.exp 32 / 2^(2*m + 1 + j.val) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
            (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega))
        _ = _ := by
          unfold budget
          rw [pow_add, pow_add, one_div, inv_pow, pow_one]
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
    _ ≤ _ := by
      rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => (1/2:ℝ)^i)]
      nlinarith [half_progression h]

def box (P : Finset ℕ) (b : ℕ → Fin h) (j : Fin h) := P.filter fun i => b i = j
def cut (m : ℕ) (j : Fin h) := 2 * (m + j.val)
abbrev kept (P : Finset ℕ) (b : ℕ → Fin h) (m : ℕ) (D : Finset ℕ) :=
  ∀ j, (D ∩ box P b j).card ≤ cut m j
abbrev border (P : Finset ℕ) (b : ℕ → Fin h) (m : ℕ) (D : Finset ℕ) :=
  ∃ j, (D ∩ box P b j).card = cut m j + 1 ∧
    ∀ l, l ≠ j → (D ∩ box P b l).card ≤ cut m l
def top (P : Finset ℕ) (b : ℕ → Fin h) (m : ℕ) := P.powerset.filter fun D => kept P b m D
def bot (P : Finset ℕ) (b : ℕ → Fin h) (m : ℕ) :=
  P.powerset.filter fun D => kept P b m D ∨ border P b m D
def alt (W : Finset (Finset ℕ)) (a : ℕ → ℝ) :=
  ∑ D ∈ W, (-1:ℝ)^D.card * (∏ i ∈ D, a i)
def trunc (a : ℕ → ℝ) (T : Finset ℕ) (k : ℕ) :=
  alt (T.powerset.filter fun D => D.card ≤ k) a

variable {P : Finset ℕ} {b : ℕ → Fin h} {a t' : ℕ → ℝ}

theorem brackets (m : ℕ) (hh : 0 < h) (hx : 0 ≤ x)
    (ha : ∀ i ∈ P, 0 ≤ a i ∧ a i ≤ 1 ∧ 0 ≤ t' i ∧ t' i ≤ x / (2:ℝ)^(b i).val) :
    let u := fun j => trunc a (box P b j) (cut m j)
    let e := fun j => layer a (box P b j) (cut m j+1)
    (∀ j, 0 ≤ u j - density a (box P b j) ∧ u j - density a (box P b j) ≤ e j) ∧
    alt (bot P b m) a ≤ density a P ∧ density a P ≤ alt (top P b m) a ∧
    alt (top P b m) a = ∏ j, u j ∧
    alt (top P b m) a - alt (bot P b m) a = ∑ j, e j * ∏ l ∈ univ.erase j, u l ∧
    ∀ D ∈ P.powerset, kept P b m D ∨ border P b m D →
      (∑ i ∈ D, t' i) ≤ x * (4*(m:ℝ)+6) := by
  exact Conjectures.Goldbach.FixedEvenBlockBonferroniBracketsAndLevel P h m b a t' x hh hx ha

#print axioms block_factor
#print axioms brackets

end ZwsAudit.Sieve
end
