import ZwsCheckCenterMoving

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

def Calibrated (S : ℕ → Finset ℕ) (wt : ℕ → ℕ → ℝ) : Prop :=
  ∀ Z ε : ℝ, 0 < Z → Z < 1/2 → 0 < ε →
    ∀ᶠ n : ℕ in atTop, Even n →
      |bill S wt n (static Z) - 3*Z^2 * bench n| ≤ ε * bench n

theorem centered (h : Budget S wt C) (hcal : Calibrated S wt) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      |bill S wt n pulse - 3/4 * bench n| ≤ ε * bench n := by
  have he1 : 0 < ε/3 := by positivity
  obtain ⟨δ,hd,hm⟩ := move h he1
  let t := min δ (min (1/4) (ε/9))
  let z := 1/2-t
  have ht : 0 < t := by unfold t;positivity
  have ht1 : t ≤ δ := min_le_left _ _
  have ht2 : t ≤ 1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have ht3 : t ≤ ε/9 := (min_le_right _ _).trans (min_le_right _ _)
  have hz : 0 < z := by dsimp [z];linarith only [ht2]
  have hz1 : z < 1/2 := by dsimp [z];linarith only [ht]
  have hz2 : |3*z^2-3/4| ≤ ε/3 := by
    rw [abs_le]
    dsimp [z]
    constructor <;> nlinarith
  filter_upwards [hm,hcal z _ hz hz1 he1,eventually_ge_atTop 72] with n h1 h2 hn ev
  have h3 := h1 ev z (by dsimp [z];linarith only [ht1]) hz1.le
  have h4 : |3*z^2*bench n - 3/4*bench n| ≤ ε/3*bench n := by
    have hb := Hinge.bench_pos hn ev
    rw [← sub_mul,abs_mul,abs_of_pos hb]
    exact mul_le_mul_of_nonneg_right hz2 hb.le
  refine (abs_sub_le _ (bill S wt n (static z)) _).trans ?_
  have h5 := abs_sub_le (bill S wt n (static z)) (3*z^2*bench n) (3/4*bench n)
  linarith only [h3,h4,h5,h2 ev]

theorem prime_calibrated (g : Global) : Calibrated Cube.field weights := by
  intro Z ε hz hu he
  filter_upwards [fixed_peak g hz hu he] with n h ev
  rw [static_eq]
  exact h ev

theorem mean (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      |bill Cube.field weights n pulse - 3/4 * bench n| ≤ ε * bench n :=
  centered prime_budget.choose_spec (prime_calibrated g) he

#print axioms centered
#print axioms prime_calibrated
#print axioms mean

end ZwsAudit.Center
end
