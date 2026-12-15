import ZwsCheckCenterModulus

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Center
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def midway (n m : ℕ) := coordinate n m / 2
def pulse (n m : ℕ) := Hinge.mark n (peak (midway n m)) m
def weights (n p : ℕ) := log n * logWeight p

def Budget (S : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n →
    (∀ p ∈ S n, n/2 < p ∧ p ≤ 5*n/8 ∧ 0 ≤ w n p) ∧
    (∑ p ∈ S n, w n p * Cube.allowance n (n-p) 1) ≤ C * bench n

def bill (S : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (n : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ p ∈ S n, w n p * f n (n-p)
def static (Z : ℝ) (n m : ℕ) := Hinge.mark n (peak Z) m

theorem prime_budget : ∃ C, Budget Cube.field weights C := by
  obtain ⟨C,hC,h⟩ := Cube.total
  refine ⟨9*C,by positivity,?_⟩
  filter_upwards [h,whole_window,eventually_ge_atTop 72] with n hs hw hn ev
  constructor
  · intro p hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    exact ⟨hl,hu,mul_nonneg (Real.log_natCast_nonneg n) (Real.log_natCast_nonneg p)⟩
  have hh := (Cube.reflected (hw ev).1 (Subset.refl (Cube.field n)) 1).trans (hs ev 1)
  simp only [Real.sqrt_one,mul_one] at hh
  simp only [weights,mul_assoc]
  rw [← mul_sum]
  linarith only [hh,mul_le_mul_of_nonneg_left (Hinge.sigma_budget hn ev) hC.le]

lemma static_eq (Z : ℝ) (n : ℕ) :
    bill Cube.field weights n (static Z) = Hinge.score n (n/2) (5*n/8) (peak Z) := by
  simp only [bill,weights,static,Hinge.score,Balance.response,Cube.field,mul_sum,mul_assoc]

#print axioms prime_budget
#print axioms static_eq

end ZwsAudit.Center
end
