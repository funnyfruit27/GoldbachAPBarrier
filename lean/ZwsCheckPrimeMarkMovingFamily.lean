import ZwsCheckPrimeMarkMovingHyperbola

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

lemma no_flag {v : ℕ × ℕ} (hv : v ∈ family X) (hw : ¬goodIndex y v)
    (hp : p ∈ cleanCore n y h a b) : Sweep.flag n p v = 0 := by
  rw [flag_iff]
  refine ite_eq_right fun ht => hw ?_
  obtain ⟨hh,hs,hr⟩ := mem_filter.mp hp
  have hb := (mem_filter.mp (mem_filter.mp hh).1).2
  exact ⟨hs.squarefree_of_dvd ht.1,hr.squarefree_of_dvd ht.2,
    fun q hq hd => hb.2.2.1 q hq (hd.trans ht.1),
    fun q hq hd => hb.2.2.2 q hq (hd.trans ht.2),(family_iff.mp hv).1⟩

lemma discard_invalid (n y h a b X : ℕ) (f : ℕ → ℝ) :
    Sweep.variation (family X) n (cleanCore n y h a b) f =
      Sweep.variation (viable y X) n (cleanCore n y h a b) f := by
  rw [viable,Sweep.variation,Sweep.variation,sum_filter]
  refine sum_congr rfl fun v hv => ?_
  by_cases he : goodIndex y v
  · rw [ite_eq_left he]
  rw [ite_eq_right he,sum_eq_zero (fun p hp => by rw [no_flag hv he hp,zero_mul]),abs_zero]

lemma broad_family (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ i : ℕ,
    Allowed n i k (viable (cut n i) (spanLimit n k)) := by
  filter_upwards [cut_ge_nat k 1,cut_large k 2 4,logNatTop.eventually (eventually_ge_atTop 1)]
    with n hn hh hl i
  apply family_fit hn _ i
  have ht := pow_le_pow_left₀ (add_nonneg zero_le_one (log_nn n))
    (by linarith only [hl] : 1+log n ≤ 2*log n) 2
  rw [mul_pow] at ht
  exact ht.trans (by norm_num;exact hh)

lemma span_covers (ha : α < 1/4) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ⌊(n:ℝ)^α⌋₊ ≤ spanLimit n k := by
  obtain ⟨k,hk⟩ := (exp_gain (sub_pos.mpr ha) 5).exists
  refine ⟨k,?_⟩
  filter_upwards [eventually_ge_atTop 1,cut_ge_nat k 1] with n hn hh
  rw [spanLimit,Nat.le_div_iff_mul_le (Nat.pow_pos hh),std_cut,cut_as_power n 2]
  refine Nat.le_floor ?_
  rw [Nat.cast_mul,Nat.cast_pow]
  have h1 : (cut n k:ℝ) ≤ (n:ℝ)^(1/((2:ℝ)^k):ℝ) := by
    rw [cut_as_power];exact Nat.floor_le (by positivity)
  refine (mul_le_mul (Nat.floor_le (by positivity)) (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 5)
    (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg n),
    ← Real.rpow_add (by positivity : (0:ℝ) < n)]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
  have hx := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^k)).mpr hk
  norm_num
  rw [div_eq_mul_inv] at hx
  linarith only [hx]

#print axioms no_flag
#print axioms discard_invalid
#print axioms broad_family
#print axioms span_covers

end ZwsAudit.PrimeMark
end
