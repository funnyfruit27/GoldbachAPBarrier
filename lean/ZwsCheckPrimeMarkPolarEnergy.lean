import ZwsCheckPrimeMarkPolarNull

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

variable {ι : Type} {s : Finset ι} {K G : ι → ι → ℝ}

def mixWave (n : ℕ) (s : Finset ι) (d e : ι → ℕ) (c : ι → ℝ) (p : ℕ) :=
  ∑ i ∈ s, c i * leanRatio (standard n) (d i) p * leanRatio (standard n) (e i) (n-p)

def mixEnergy (n : ℕ) (s : Finset ι) (d e : ι → ℕ) (c : ι → ℝ) :=
  ∑ p ∈ twinSet n, log p * log (n-p:ℕ) * mixWave n s d e c p ^ 2

lemma mix_energy_eq (n : ℕ) (s : Finset ι) (d e : ι → ℕ) (c : ι → ℝ) :
    mixEnergy n s d e c = quadEval s c (mixBase n d e) := by
  have h1 := quad_eval_sum s c (twinSet n)
    (fun p i j => polarX n (d i) (d j) p * polarX n (e i) (e j) (n-p))
  unfold mixBase polarBase joint
  rw [h1,mixEnergy]
  refine sum_congr rfl fun p _ => ?_
  rw [mixWave,sq,sum_mul,mul_sum,quadEval]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun j _ => by rw [polarX,polarX];ring

lemma quad_error (c : ι → ℝ) (h : ∀ i ∈ s, ∀ j ∈ s, |K i j - G i j| ≤ Z) :
    |quadEval s c K - quadEval s c G| ≤ Z * (∑ i ∈ s, |c i|)^2 := by
  rw [quadEval,quadEval,← sum_sub_distrib,sq,sum_mul,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  rw [← sum_sub_distrib,mul_sum,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj => ?_)
  rw [← mul_sub,abs_mul,abs_mul,mul_comm Z]
  exact mul_le_mul_of_nonneg_left (h i hi j hj) (by positivity)

theorem mix_energy_rate (g : Global) (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ (s : Finset ι) (d e : ι → ℕ), MixSpace n α s d e →
      ∀ c : ι → ℝ, |mixEnergy n s d e c - quadEval s c (mixModel n d e (n*centralMass n))| ≤
        ε * logUnit n A * (∑ i ∈ s, |c i|)^2 := by
  filter_upwards [polar_entry g ha A he] with n ht ev s d e hs c
  rw [mix_energy_eq]
  refine quad_error c fun i hi j hj => ?_
  unfold mixBase mixModel mixFixed
  rw [show ∀ X : ℝ, X + (n*centralMass n - capacityAt n / 4) =
    X - capacityAt n/4 + n*centralMass n by intro X; ring]
  exact ht ev _ (hs i hi).1 _ (hs j hj).1 _ (hs i hi).2 _ (hs j hj).2

theorem mix_stable (g : Global) (ha : α < 1/4) (A B : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ (s : Finset ι) (d e : ι → ℕ), MixSpace n α s d e →
      ∀ c : ι → ℝ, (∑ i ∈ s, |c i|) ≤ log n ^ B →
      |mixEnergy n s d e c - quadEval s c (mixModel n d e (n*centralMass n))| ≤
        ε * logUnit n A := by
  filter_upwards [mix_energy_rate (ι:=ι) g ha (A+B*2) he,eventually_ge_atTop 2,
    logNatTop.eventually (eventually_gt_atTop 0)] with n ht hn hl ev s d e hs c hc
  have h1 := capacity_nonneg hn ev
  refine (ht ev s d e hs c).trans ?_
  unfold logUnit
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hc 2)
    (by positivity : 0 ≤ ε*(capacityAt n / log n^(A+B*2)))).trans_eq ?_
  rw [pow_add,pow_mul]
  field_simp

#print axioms mix_energy_eq
#print axioms quad_error
#print axioms mix_energy_rate
#print axioms mix_stable

end ZwsAudit.PrimeMark
end
