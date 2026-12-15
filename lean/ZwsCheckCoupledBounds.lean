import ZwsCheckCoupledSplit

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Coupled
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem one_piece (hn : 1 ≤ n) (h : Piece n a b) :
    exactPairs n a b ≤ n * centralMass n := by
  rw [← total_pair hn,half_character,half_character]
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc h.left h.right)
    (fun _ _ _ => pair_nn _ _)

theorem under_miss (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      centralMass n ≤ ZwsAudit.threshold n →
      (∀ F : Tiles, lawful n F → collect n (asymPrice C n) F ≤ limitMass n) ∧
      (∀ a b, Piece n a b → -asymPrice C n ≤ recoveryValue n a b ∧
        recoveryValue n a b ≤ limitMass n + asymPrice C n) := by
  obtain ⟨C,hC,h⟩ := compare_all g
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n hv hn hc
  have hx : n * centralMass n ≤ limitMass n :=
    mul_le_mul_of_nonneg_left hc (by positivity)
  refine ⟨fun F hf => (pool hn hv F hf).trans hx,?_⟩
  intro a b hw
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hv _ _ hw)
  have h₃ := (one_piece hn hw).trans hx
  have h₀ : 0 ≤ exactPairs n a b := by
    rw [half_character]
    exact sum_nonneg fun _ _ => pair_nn _ _
  constructor <;> linarith only [h₀,h₁,h₂,h₃]

theorem margin (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
      ∀ a b, Piece n a b →
        model n a b + model n (reverseCut n b) (reverseCut n a) + addUp n a b reserve +
          addUp n a b tail ≤
        flatDouble n a b + addUp n a b cost + (1+ε) * limitMass n := by
  filter_upwards [precise_all g he,eventually_ge_atTop 72,
    logNatTop.eventually (eventually_ge_atTop 8)] with n h hn hl ev hc a b hw
  have h1 := (abs_le.mp (h ev a b hw)).1
  have h2 : exactPairs n a b ≤ limitMass n :=
    (one_piece (by omega) hw).trans (mul_le_mul_of_nonneg_left hc (by positivity))
  rw [recoveryValue,mainValue,decompose (hw.frame hn hl)] at h1
  linarith only [h1,h2]

#print axioms one_piece
#print axioms under_miss
#print axioms margin

end ZwsAudit.Coupled
end
