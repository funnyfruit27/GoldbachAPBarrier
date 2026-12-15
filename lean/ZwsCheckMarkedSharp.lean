import ZwsCheckMarkedEighth

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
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
open ZwsAudit.Rougher
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem final_cost (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ a b, Piece n a b →
    charges n (standard n) (Tune.loss n (standard n) a b (1/32)) ((n:ℝ)^(1/32:ℝ) * standard n) ≤
      allowance n j := by
  filter_upwards [eventually_ge_atTop 4096,env_small 2 (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ)<1/32),logs_small j 10 (by norm_num : (0:ℝ)<1/16),
    logNatTop.eventually (eventually_gt_atTop 0)] with n hn hc hl hp a b hw
  rw [one_mul] at hc
  refine (edge_total hn hw (1/32)).trans ?_
  rw [allowance,le_div_iff₀ (by positivity)]
  have h1 := mul_le_mul (root_standard hn) hc (sq_nonneg _) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (n:ℝ)^(3/4+1/32:ℝ))
  calc
    _ = (10 * log n ^ j) * (((Nat.sqrt (standard n)):ℝ)*envelope n ^ 2 *
        (n:ℝ)^(3/4+1/32:ℝ)) := by ring
    _ ≤ (n:ℝ)^(1/16:ℝ) * ((n:ℝ)^(1/8:ℝ) * (n:ℝ)^(1/32:ℝ) * (n:ℝ)^(3/4+1/32:ℝ)) :=
      mul_le_mul hl h2 (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by positivity),← Real.rpow_add (by positivity),
        ← Real.rpow_add (by positivity)]
      norm_num

def rangeLimit (n j : ℕ) := Rougher.cutoff n (2*j+91)

theorem double_test (g : Global) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n →
    ∀ U V : Finset ℕ, tiny (rangeLimit n j) U → tiny (rangeLimit n j) V →
    ∀ f, admissible f → ∀ a b, Piece n a b →
    |errorAt n a b - valued n a b (standard n) (modulus U) (modulus V) f| ≤ 3 * allowance n j := by
  filter_upwards [ready_edges g (by norm_num : (0:ℝ)<1/32),
    set_up g zero_lt_one,discard,final_cost j,eventually_ge_atTop 4096,
    (Real.tendsto_log_atTop.comp logNatTop).eventually (eventually_ge_atTop 1)]
    with n h hs ht hv hn hl ev U V hu hw f hf a b hab
  have hq := (standard_scale hn).ok
  obtain ⟨C,T,hr,_⟩ := hs ev (standard n) hq
  have ha := allowed hn hl (2*j+91)
  obtain ⟨α,hfit,hsl⟩ := ha.choose hn (lt_of_lt_of_le (by norm_num) hr.high)
  have h1 := (rectangular hf (h ev _ hq a b hab) (modulus U) (modulus V)).trans (hv a b hab)
  have h2 := ht _ _ _ hr _ _ hfit j hsl U V hu hw f hf a b hab
  rw [abs_sub_comm] at h2
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

#print axioms final_cost
#print axioms double_test

end ZwsAudit.Marked
end
