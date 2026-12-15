import ZwsCheckCenterPair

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

def Close (T ε : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n →
    |number n / 8 + remainder T n - 3/4 * bench n| ≤ ε * bench n

theorem asymptotic (g : Global) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ T : ℝ, 0 < T → T ≤ δ → Close T ε := by
  obtain ⟨δ,hd,hu,h⟩ := formula g (show 0<ε/2 by positivity)
  refine ⟨δ,hd,hu,fun T ht hv => ?_⟩
  filter_upwards [h T ht hv,counting he,eventually_ge_atTop 72] with n h1 h2 hn ev
  obtain ⟨h3,h4⟩ := abs_le.mp (h1 ev)
  obtain ⟨h5,h6⟩ := abs_le.mp (h2 ev)
  rw [abs_le]
  constructor <;> linarith only [h3,h4,h5,h6,mul_pos he (Hinge.bench_pos hn ev)]

lemma miss (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
       number n ≤ ε * bench n := by
  filter_upwards [logNatTop.eventually (eventually_ge_atTop 2),
    logNatTop.eventually (eventually_ge_atTop (2/ε)),eventually_ge_atTop 72,
    counting (show 0 < ε/2 by positivity)] with n hl ht hn h ev hc
  have h1 : 0 < log n := by linarith only [hl]
  have h2 : trueMass n ≤ ε/2 * bench n :=
    (Hinge.miss_budget hn ev hl hc).trans (by
      rw [div_le_iff₀ h1]
      linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp ht) (Hinge.bench_pos hn ev).le])
  linarith only [(primary_bound (by omega : 2 ≤ n)).1,h2,(abs_le.mp (h ev)).2]

def Saturates (T ε : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
    |remainder T n - 3/4 * bench n| < ε * bench n

theorem forced (g : Global) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ T : ℝ, 0 < T → T ≤ δ → Saturates T ε := by
  obtain ⟨δ,hd,hu,h⟩ := asymptotic g (show 0<ε/2 by positivity)
  refine ⟨δ,hd,hu,fun T ht hv => ?_⟩
  filter_upwards [h T ht hv,miss he,eventually_ge_atTop 72] with n h1 h2 hn ev hc
  have h3 : 0 ≤ number n := by unfold number;positivity
  obtain ⟨h4,h5⟩ := abs_le.mp (h1 ev)
  rw [abs_lt]
  constructor <;> linarith only [h2 ev hc,h3,h4,h5,mul_pos he (Hinge.bench_pos hn ev)]

#print axioms asymptotic
#print axioms miss
#print axioms forced

end ZwsAudit.Center
end
