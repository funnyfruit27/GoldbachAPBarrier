import ZwsCheckCenterDiscard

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

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {S : ℕ → Finset ℕ} {wt : ℕ → ℕ → ℝ}

def compactValue (S : ℕ → Finset ℕ) (wt : ℕ → ℕ → ℝ) (T : ℝ) (n : ℕ) :=
  bill S wt n (triples T) + bill S wt n (evenPart T)

lemma decompose (S : ℕ → Finset ℕ) (wt : ℕ → ℕ → ℝ) (T : ℝ) (n : ℕ) :
    bill S wt n (reduced T) = bill S wt n primary + compactValue S wt T n := by
  simp only [bill,reduced,compactValue,mul_add,sum_add_distrib,add_assoc]

theorem compact (h : Budget S wt C) (hw : Light S wt) (hcal : Calibrated S wt) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ T : ℝ, 0 < T → T ≤ δ →
      ∀ᶠ n : ℕ in atTop, Even n →
        |bill S wt n primary + compactValue S wt T n - 3/4 * bench n| ≤ ε * bench n := by
  have hp := price_pos
  have hc := h.1
  refine ⟨min 1 ((ε/(3*price*C))^2),by positivity,min_le_left _ _,fun T ht hu => ?_⟩
  have h1 : sqrt T ≤ ε/(3*price*C) := by
    have hh := Real.sqrt_le_sqrt (hu.trans (min_le_right _ _))
    rwa [Real.sqrt_sq (by positivity)] at hh
  have h2 := (le_div_iff₀ (by positivity : 0 < 3*price*C)).mp h1
  have he1 : 0 < ε/3 := by positivity
  filter_upwards [clean_bill h hw ht (hu.trans (min_le_left _ _)) he1,centered h hcal he1,
    eventually_ge_atTop 72] with n h3 h4 hn ev
  rw [← decompose]
  refine (abs_sub_le _ (bill S wt n pulse) _).trans ?_
  rw [abs_sub_comm (bill S wt n (reduced T))]
  linarith only [h3 ev,h4 ev,mul_le_mul_of_nonneg_right h2 (Hinge.bench_pos hn ev).le]

def remainder (T : ℝ) (n : ℕ) := compactValue Cube.field weights T n

def mainTerm (n : ℕ) := bill Cube.field weights n primary

def Precise (T ε : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n →
    |mainTerm n + remainder T n - 3/4 * bench n| ≤ ε * bench n

theorem formula (g : Global) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ T : ℝ, 0 < T → T ≤ δ → Precise T ε :=
  compact prime_budget.choose_spec prime_light (prime_calibrated g) he

#print axioms decompose
#print axioms compact
#print axioms formula

end ZwsAudit.Center
end
