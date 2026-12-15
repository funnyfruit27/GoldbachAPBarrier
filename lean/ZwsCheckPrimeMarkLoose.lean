import ZwsCheckPrimeMarkLightRow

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

def skipped (n l u : ℕ) := loose n (primaryLevel l) (gateAt l) l (firstBand n (sideLevel l u))

lemma skipped_sub (hp : p ∈ cluster n l j u) (hc : (marked (baseCut n l) (n-p)).card < l) :
    p ∈ skipped n l u := by
  obtain ⟨r,hr,hx⟩ := mem_biUnion.mp (mem_inter.mp hp).1
  exact mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hx,hc⟩⟩

theorem loose_upper (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 32 ≤ l → ∀ᶠ n : ℕ in atTop, Even n → ∀ U ⊆ growers n,
      (loose n (primaryLevel l) (gateAt l) l U).card * log n^2 ≤
        C*2^(14*l)*capacityAt n*tiltMass n U := by
  obtain ⟨C,hC,h⟩ := scarce_row g
  refine ⟨C,hC,?_⟩
  intro l hl
  filter_upwards [h l hl,cut_ge_nat 6 65536,eventually_ge_atTop 2,
    logNatTop.eventually (eventually_gt_atTop 0)] with n ha hy hn hL ev U hu
  have hs := capacity_nonneg hn ev
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tilt_lower hL hy hu) (by positivity))
  have ht : ((loose n (primaryLevel l) (gateAt l) l U).card:ℝ) ≤
      ∑ r ∈ U, ((scarce n (primaryLevel l) (gateAt l) l r).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  refine (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans ?_
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hp := (grower_scale (j:=6) hy le_rfl (hu hr)).1
  rw [← div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast hp.pos : 0 < (r:ℝ))]
  exact le_trans (le_of_eq (by ring)) (ha ev _ (hu hr))

lemma loose_exponent (hu : u ≤ 15*l) (hc : 0 < C) (he : 8*C ≤ ε*2^l) :
    C*2^(14*l)*(8*widthAt (sideLevel l u)) ≤ ε := by
  have ht : l+14*l ≤ sideLevel l u := by unfold sideLevel primaryLevel; omega
  have he' : 0 ≤ ε := nonneg_of_mul_nonneg_left
    (le_trans (by positivity : 0 ≤ 8*C) he) (by positivity)
  rw [← mul_assoc,widthAt,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ 2^(14*l))
  rw [mul_assoc ε,← pow_add] at h
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (by norm_num) ht) he'))
  exact le_of_eq (by ring)

theorem skipped_small (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n → ∀ u : ℕ, u ≤ 15*l →
      (skipped n l u).card * log n^2 ≤ ε * capacityAt n := by
  obtain ⟨C,hC,h⟩ := loose_upper g
  filter_upwards [eventually_ge_atTop 32,exp_gain he (8*C)] with l hl hd
  have hx : ∀ᶠ n : ℕ in atTop, ∀ u ∈ range (15*l+1),
      tiltMass n (firstBand n (sideLevel l u)) ≤ 8*widthAt (sideLevel l u) := by
    refine (eventually_all_finset _).mpr fun u hu => ?_
    exact (mass_linear (side_ge (Nat.le_of_lt_succ (mem_range.mp hu)))).mono fun _ h0 => h0.2
  filter_upwards [h l hl,hx,eventually_ge_atTop 2] with n ha hb hn ev u hu
  have hh := capacity_nonneg hn ev
  refine (ha ev _ (first_sub n (side_ge hu))).trans ?_
  rw [mul_right_comm _ (capacityAt n)]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (hb u (mem_range.mpr (Nat.lt_succ_of_le hu))) (by positivity)).trans
      (loose_exponent hu hC hd)) hh

#print axioms skipped_sub
#print axioms loose_upper
#print axioms loose_exponent
#print axioms skipped_small

end ZwsAudit.PrimeMark
end
