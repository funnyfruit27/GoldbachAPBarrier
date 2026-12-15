import ZwsCheckRougherStandard

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def fuel (n j : ℕ) := ((44 + 4*j:ℕ):ℝ) * log (log n)

def cutoff (n j : ℕ) := ⌊exp (log (standard n) * log (log (log n)) / fuel n j)⌋₊

lemma allowed (hn : 4096 ≤ n) (hl : 1 ≤ log (log n)) (j : ℕ) :
    useful n j (cutoff n j) := by
  have hh := (standard_scale hn).lower
  have ht : 0 ≤ log (log (log n)) := log_nonneg hl
  have hl' : 0 < log (log n) := lt_of_lt_of_le zero_lt_one hl
  have hp : 0 < fuel n j := by unfold fuel;positivity
  have hq := log_nn (standard n)
  have h1 : 1 ≤ cutoff n j := Nat.le_floor (by rw [Nat.cast_one];exact one_le_exp (by positivity))
  have h2 : log (cutoff n j) ≤ log (standard n) * log (log (log n)) / fuel n j := by
    rw [← exp_le_exp,exp_log (by positivity)]
    exact Nat.floor_le (exp_pos _).le
  have he : log (log (log n)) ≤ fuel n j := by
    refine (Real.log_le_self hl'.le).trans (le_mul_of_one_le_left hl'.le ?_)
    exact_mod_cast (show 1 ≤ 44 + 4*j by omega)
  have h3 := (le_div_iff₀ hp).mp h2
  have h4 : log (cutoff n j) ≤ log (standard n) :=
    (mul_le_mul_iff_of_pos_right hp).mp (h3.trans (mul_le_mul_of_nonneg_left he hq))
  have hs : (cutoff n j:ℝ) ≤ standard n := by
    have hu : 1 ≤ standard n := hh
    rwa [← exp_le_exp,exp_log (by positivity),exp_log (by positivity)] at h4
  have h5 : (standard n:ℝ) ≤ n := by
    have h6 := (standard_scale hn).ok.2
    have h7 : √(n:ℝ) ≤ n := (sqrt_le_iff.mpr ⟨by positivity,
      by have : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
         nlinarith⟩)
    refine le_trans ?_ (h6.trans h7)
    unfold standard
    push_cast
    linarith [show (0:ℝ) ≤ optimum n 1 by positivity]
  refine ⟨h1,Nat.cast_le.mp (hs.trans h5),?_⟩
  rw [mul_comm]
  exact h3

def formula (n j a b : ℕ) :=
  assessment n a b (standard n) (modulus (Cap.primesTo (cutoff n j)))

theorem all_subsets (g : Global) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ z, useful n j z → ∀ U, tiny z U →
      ∀ a b, Piece n a b →
        |exactPairs n a b - assessment n a b (standard n) (modulus U)| ≤ 2 * allowance n j := by
  filter_upwards [combine g (by norm_num : (0:ℝ)<1/8),loss_pay j,eventually_ge_atTop 4096,
    logNatTop.eventually (eventually_gt_atTop 1)] with n hh hp hn hl ev z hz U hu a b hw
  obtain ⟨α,hα,hs⟩ := hz.choose hn hl
  rw [two_mul]
  exact (hh ev _ (standard_scale hn).ok z α hα j hs U hu a b hw).trans
    (add_le_add (hp a b hw) le_rfl)

theorem individual (g : Global) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
      |exactPairs n a b - formula n j a b| ≤ 2 * allowance n j := by
  filter_upwards [all_subsets g j,eventually_ge_atTop 4096,
    (Real.tendsto_log_atTop.comp logNatTop).eventually (eventually_ge_atTop 1)]
    with n h hn hl ev
  exact h ev _ (allowed hn hl j) (Cap.primesTo (cutoff n j)) (fun _ h => h)

#print axioms allowed
#print axioms all_subsets
#print axioms individual

end ZwsAudit.Rougher
end
