import ZwsCheckPrimeMarkEdgeLin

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

lemma edge_prices (hn : 4096 ≤ n) (hd : d ∈ Icc 1 n) :
    |edgeA (standard n) d| ≤ 34 * envelope n ^ 3 ∧
    |edgeB (standard n) d| ≤ 34 * envelope n ^ 3 := by
  obtain ⟨hq,h1⟩ := standard_upper hn
  have hu : standard n ≤ n := by omega
  have hb := atom_bound (by omega : 1 ≤ n) hu hd
  have hc := atom_bound (by omega : 1 ≤ n) hq hd
  have hg := gap_lower h1
  have he := env_one n
  have hd' : envelope n ^ 2 ≤ envelope n ^ 3 :=
    pow_le_pow_right₀ he (by decide)
  have hp : |edgeA (standard n) d| ≤ 32*envelope n^2 := by
    have hq' := abs_sub (atomCoef (8 * standard n) d) (atomCoef (standard n) d)
    have hx : 0 < gap (standard n) := by linarith
    rw [edgeA,abs_div,abs_of_pos hx,div_le_iff₀ hx]
    linarith only [hc,hb,hq',mul_le_mul_of_nonneg_left hg
      (by positivity : 0 ≤ 32*envelope n ^ 2)]
  refine ⟨by linarith only [hp,hd',sq_nonneg (envelope n)],?_⟩
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_nonneg (level_nn _)]
  have ht := mul_le_mul hp (level_upper (by omega : 1 ≤ n) hu)
    (level_nn _) (by positivity)
  linarith only [ht,hb,hd']

lemma edge_available : ∀ᶠ n : ℕ in atTop, ∀ d ∈ Icc 1 n,
    |edgeA (standard n) d| ≤ log n ^ 4 ∧ |edgeB (standard n) d| ≤ log n ^ 4 := by
  filter_upwards [eventually_ge_atTop 4096,logNatTop.eventually (eventually_ge_atTop 1),
    logNatTop.eventually (eventually_ge_atTop (34 * logScale ^ 3))] with n hn hl ht d hd
  have hh : 34 * envelope n ^ 3 ≤ log n ^ 4 := by
    calc
      _ ≤ 34 * (logScale * log n)^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (env_nn n) (env_compare hl) _) (by norm_num)
      _ = 34 * logScale^3 * log n^3 := by ring
      _ ≤ log n * log n^3 :=
        mul_le_mul_of_nonneg_right ht (by have := log_nn n;positivity)
      _ = _ := by ring
  exact ⟨(edge_prices hn hd).1.trans hh,(edge_prices hn hd).2.trans hh⟩

lemma edge_limit (hn : 1 ≤ n) (ha : α ≤ 1/4) (hh : D ≤ powerAt n α) :
    D ≤ standard n := by
  rw [std_cut,cut_as_power]
  refine hh.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hn : (1:ℝ) ≤ n) ?_))
  norm_num
  exact ha

#print axioms edge_prices
#print axioms edge_available
#print axioms edge_limit

end ZwsAudit.PrimeMark
end
