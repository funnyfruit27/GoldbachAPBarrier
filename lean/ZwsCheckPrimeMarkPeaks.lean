import ZwsCheckPrimeMarkGap
import ZwsCheckPrimeMarkShift
import ZwsCheckPrimeMarkCollect

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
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
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem max_ridge (hk : 6 ≤ k) (u : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 0 < t →
      ridge (standard n) (ceilingAt n k) (cut n u) t ≤
        (2:ℝ)^(u+1)*5 / 2^k := by
  obtain ⟨C,hc,h⟩ := hill
  filter_upwards [cut_ge_nat k 4,cut_ge_nat u 4,eventually_ge_atTop 2,
    logNatTop.eventually (eventually_ge_atTop ((log 2 + C) * (2:ℝ)^k))]
    with n hz hu hn hl t ht
  obtain ⟨hd,hdq,_⟩ := scale_safe hk hz
  have hp := hz.trans ((cut_dec n hk).trans hd)
  have hx := Real.log_pos (show (1:ℝ) < cut n u by exact_mod_cast
    (by omega : 1 < cut n u))
  have he := h (by omega : 1 ≤ ceilingAt n k) hdq hu ht
  obtain ⟨h1,h2,_⟩ := edge_logs hk hz
  have h3 := (div_le_iff₀ hx).mp (log_ratio (by omega : 1 ≤ n) hu)
  have ha := mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ 2^k)
  have hb := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ 2^k)
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2^k)]
  exact le_of_mul_le_mul_left (by linarith only [ha,hb,h2,h3,hl]) hx

lemma long_price :
    ∃ K : ℝ, 0 < K ∧ ∀ {u n : ℕ}, 4 ≤ cut n u →
      PrimeMark.price (cut n u) (standard n) ≤ K * (u+1:ℝ) := by
  obtain ⟨C,hc,h⟩ := prime_price
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨C+log 2,by positivity,?_⟩
  intro u n hu
  have hn := hu.trans (cut_below n u)
  have hn' : 1 ≤ n := by omega
  have hl := log_pos (show (1:ℝ) < n by exact_mod_cast (by omega : 1 < n))
  have hx := log_pos (show (1:ℝ) < cut n u by exact_mod_cast (by omega : 1 < cut n u))
  have hs : later (cut n u) (standard n) ⊆ later (cut n u) n := by
    rw [std_cut]
    exact sdiff_subset_sdiff (filter_subset_filter _ (Icc_subset_Icc le_rfl
      (cut_below n 2))) (Subset.refl _)
  have he := Real.log_le_log (div_pos hl hx) (log_ratio hn' hu)
  rw [log_pow] at he
  push_cast at he
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    ((h hu (cut_below n u)).trans ?_)
  linarith only [he,mul_nonneg hc.le (Nat.cast_nonneg (α:=ℝ) u)]

#print axioms max_ridge
#print axioms long_price

end ZwsAudit.PrimeMark
end
