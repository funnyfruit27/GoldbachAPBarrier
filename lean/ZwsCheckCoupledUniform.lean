import ZwsCheckCoupledIdentity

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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def crtConst : ℝ := 4 * 15728640^2

lemma crt_lower (hl : 1 ≤ log n) : crtCost n ≤ asymPrice crtConst n := by
  have hp : 0 < log n := by linarith
  have hx : √(log n) ≤ log n := Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith⟩
  have hy : log n ^ 2 * √(log n) ≤ log n ^ 8 :=
    (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans (by
      rw [← pow_succ]; exact pow_le_pow_right₀ hl (by decide))
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hy

lemma merge_error {x y z : ℝ} (hx : |x| ≤ asymPrice C n) (hy : |y| ≤ asymPrice C n)
    (hz : |z| ≤ crtCost n) (hl : 1 ≤ log n) :
    |x+y-z| ≤ asymPrice (2*C+crtConst) n := by
  refine (abs_sub _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add hx hy)) (hz.trans (crt_lower hl))).trans_eq ?_)
  unfold asymPrice
  ring

theorem compare_all (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ a b, Piece n a b →
      |exactPairs n a b - recoveryValue n a b| ≤ asymPrice C n := by
  obtain ⟨D,hD,hh⟩ := frame_signal g
  refine ⟨2*D+crtConst,by unfold crtConst; positivity,?_⟩
  filter_upwards [hh,eventually_ge_atTop 72,logNatTop.eventually (eventually_ge_atTop 8)]
    with n h hn hl a b hw
  have h1 := hw.frame hn hl
  have h2 := (hw.back (by omega)).frame hn hl
  rw [exact_relation hn hl hw,jointCost,← cross_formula h1,← cross_formula h2,
      ← comparison h1]
  exact merge_error (h _ _ h1) (h _ _ h2) (uniform_crt h1) (by linarith only [hl])

theorem precise_all (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
      |exactPairs n a b - recoveryValue n a b| ≤ ε * limitMass n := by
  obtain ⟨C,hC,hh⟩ := compare_all g
  filter_upwards [hh,Quint.small hC he] with n h hu ev a b hw
  exact (h _ _ hw).trans (hu ev)

#print axioms compare_all
#print axioms precise_all

end ZwsAudit.Coupled
end
