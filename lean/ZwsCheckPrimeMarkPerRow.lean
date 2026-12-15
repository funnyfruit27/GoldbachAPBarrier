import ZwsCheckPrimeMarkLogs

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

def sampleFee (i : ℕ) := 26 * ((2:ℝ)^(i+1))^2

lemma fixed_cost (hn : 2 ≤ n) (ev : Even n) (hi : 4 ≤ i) (hz : 4 ≤ cut n i)
    (hr : Nat.Prime r) (hb : 32*r^2 ≤ n)
    (hu : ∀ p ∈ U, Twins.both n (cut n i) p) (hv : ∀ p ∈ U, r ∣ p) :
    (r:ℝ) * U.card * log n ^ 2 ≤ sampleFee i * capacityAt n := by
  have h0 := Twins.discount hn ev hz (mature hi hz) hu hr.pos (by omega : r^2 ≤ n)
  rw [filter_true_of_mem hv,le_div_iff₀ (by exact_mod_cast hr.pos : (0:ℝ) < r)] at h0
  have hx := pow_le_pow_left₀ (div_nonneg (log_nn n) (log_nn _))
    (log_ratio (by omega : 1 ≤ n) hz) 2
  have hw := mul_le_mul_of_nonneg_left hx
    (by have := capacity_nonneg hn ev; positivity : 0 ≤ 26*capacityAt n)
  rw [div_pow] at hw
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right h0 (sq_nonneg (log n))).trans ?_)
  · exact le_of_eq (by ring)
  rw [sampleFee,capacityAt,Twins.scale]
  unfold capacityAt at hw
  simp only [div_eq_mul_inv] at hw ⊢
  linarith only [hw]

lemma grower_dvd (hr : Nat.Prime r) (hb : 32*r^2 ≤ n)
    (hp : p ∈ crop n r z) : r ∣ p := by
  obtain ⟨_,_,_,rfl⟩ := (crop_info hr hb hp).2.2
  exact dvd_mul_right ..

lemma raw_accuracy (i : ℕ) (hi : 6 ≤ i) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ growers n,
      |(r:ℝ)*rawRow n i r - tilted n r * ((r:ℝ)*log n*rowTheory n i r)| ≤
        capacityAt n / 2^i := by
  filter_upwards [eventually_ge_atTop 2,cut_ge_nat 6 65536,cut_ge_nat i 4,
    logNatTop.eventually (eventually_gt_atTop 0),logNatTop.eventually
      (eventually_ge_atTop (4*log 4*sampleFee i*2^i))] with n hn hy hz hl h0 ev r hr
  obtain ⟨hp,_,_,_,hb⟩ := grower_scale (j:=6) hy le_rfl hr
  let U := crop n r (cut n i)
  have hu : ∀ p ∈ U, Twins.both n (cut n i) p := by
    intro p h
    have hx : p ∈ harvest n i := mem_biUnion.mpr ⟨r,hr,h⟩
    exact (harvest_info hy hi (le_refl 6) (by omega) hx).2.2.1
  have hs := fixed_cost hn ev (by omega) hz hp hb hu (fun p h => grower_dvd hp hb h)
  have he : |rawRow n i r - tilted n r * log n * rowTheory n i r| ≤
      U.card * (4*log 4 * log n) := by
    rw [rawRow,rowTheory,mul_sum,← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p h => adjust_at hl hp hb h)
  rw [show (r:ℝ) * rawRow n i r - tilted n r * (r*log n*rowTheory n i r) =
    r*(rawRow n i r - tilted n r*log n*rowTheory n i r) by ring,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg r)]
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans ?_
  rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)^i)]
  apply le_of_mul_le_mul_right _ hl
  have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 4*log 4*2^i),
    mul_le_mul_of_nonneg_right h0 (capacity_nonneg hn ev)]

#print axioms fixed_cost
#print axioms grower_dvd
#print axioms raw_accuracy

end ZwsAudit.PrimeMark
end
