import ZwsCheckPrimeMarkSharpLink

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma row_budget (g : Global) :
    ∀ᶠ n : ℕ in atTop, ∀ a b Q : ℕ, Frame n a b → Q ≤ a → (Q:ℝ) ≤ (n:ℝ)^(1/4:ℝ) →
      ∀ S : ℝ, 0 ≤ S → S ≤ (n:ℝ)^(1/8:ℝ) →
      S * |∑ p ∈ Ioc a b, leftDiff n Q p| ≤ n := by
  obtain ⟨K,hk,h⟩ := Coupled.aprime g
  filter_upwards [env_small 4 hk.le (by norm_num : (0:ℝ)<1/8)] with n hn
  intro a b Q hw hq hu S hs hS
  have he := env_nn n
  have hl := hw.large
  have hp : 0 < (n:ℝ) := by positivity
  have h0 : 0 ≤ K*apErr n := by unfold apErr; positivity
  have hr := left_bound hw h0 (h hw) hq hw.sorted le_rfl
  have hy : log n ≤ Tune.envelope n := by linarith only [env_big n]
  calc
    _ ≤ S*((Q:ℝ)*Tune.envelope n^2*(K*apErr n)) := mul_le_mul_of_nonneg_left hr hs
    _ = S*Q*√(n:ℝ)*(K*Tune.envelope n^2*log n^2) := by unfold apErr; ring
    _ ≤ (n:ℝ)^(1/8:ℝ)*(n:ℝ)^(1/4:ℝ)*√(n:ℝ)*(K*Tune.envelope n^2*Tune.envelope n^2) := by
      have := log_nn n
      gcongr
    _ = (n:ℝ)^(1/8:ℝ)*(n:ℝ)^(1/4:ℝ)*√(n:ℝ)*(K*Tune.envelope n^4) := by ring
    _ ≤ (n:ℝ)^(1/8:ℝ)*(n:ℝ)^(1/4:ℝ)*√(n:ℝ)*(n:ℝ)^(1/8:ℝ) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
      norm_num

lemma level_lower : ∀ᶠ X : ℕ in atTop, (X:ℝ)^(3/16:ℝ) ≤ SparseMid.level X := by
  filter_upwards [logs_small 2 2 (by norm_num : (0:ℝ)<1/16),
    SparseMid.params 1] with X h p
  have hx := p.big
  have hl := p.log1
  have hp : (0:ℝ)<X := by positivity
  have hq : (1:ℝ) ≤ SparseMid.level X := by exact_mod_cast (show 1 ≤ SparseMid.level X by have := p.two; omega)
  have h1 := Nat.lt_floor_add_one ((X:ℝ)^(1/4:ℝ)/log X^2)
  change _ < (SparseMid.level X:ℝ)+1 at h1
  have h2 : (X:ℝ)^(1/4:ℝ) ≤ (2*(SparseMid.level X:ℝ))*log X^2 :=
    (div_le_iff₀ (by positivity)).mp (by linarith only [h1,hq])
  have h3 := mul_le_mul_of_nonneg_left h (show 0 ≤ (X:ℝ)^(3/16:ℝ) by positivity)
  rw [← Real.rpow_add hp,show (3/16:ℝ)+1/16=1/4 by norm_num] at h3
  apply le_of_mul_le_mul_right _ (show 0 < 2*log X^2 by positivity)
  linarith only [h2,h3]

lemma level_upper (hp : 1 ≤ log X) (hu : X ≤ n) : (SparseMid.level X:ℝ) ≤ (n:ℝ)^(1/4:ℝ) := by
  have hq : (SparseMid.level X:ℝ) ≤ (X:ℝ)^(1/4:ℝ) :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp (n:=2))).trans (SparseMid.lev_up hp)
  exact hq.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num))

#print axioms row_budget
#print axioms level_lower
#print axioms level_upper

end ZwsAudit.PrimeMark
end
