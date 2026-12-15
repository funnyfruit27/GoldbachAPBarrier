import ZwsCheckPrimeMarkTiltWidth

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

def tiltWeight (n : ℕ) (U : Finset ℕ) (t : ℕ) :=
  17/40 + (23/40*oneCoat n t U) / Sieve.density (localMass n) U

lemma TiltData.pos (h : TiltData n U) : 0 < Sieve.density (localMass n) U :=
  lt_of_lt_of_le (by norm_num) h.floor

lemma TiltData.bounds (h : TiltData n U) (t : ℕ) :
    0 ≤ tiltWeight n U t ∧ tiltWeight n U t ≤ 159/100 := by
  obtain ⟨h1,h2⟩ := coat_bounds n t h.high
  have h3 := h.pos
  unfold tiltWeight
  refine ⟨by positivity,?_⟩
  rw [← le_sub_iff_add_le',div_le_iff₀ h3]
  linarith only [h.floor,h2]

lemma TiltData.miss (h : TiltData n U) (ht : Sieve.survives U t) :
    tiltWeight n U t ≤ 159/200 := by
  rw [tiltWeight,coat_clear n ht,← le_sub_iff_add_le',div_le_iff₀ h.pos]
  linarith only [h.floor,h.low]

theorem tilt_unseen [NeZero M] [NeZero d] (hd : d ∣ M) (hs : U ⊆ M.primeFactors)
    (hc : TouchOne d U) (h : TiltData n U) (f : ZMod d → ℝ) :
    (∑ u, unitProbe hd f u * tiltWeight n U (twinVal n u)) =
      (∑ u, unitProbe hd f u) := by
  have h1 := h.pos
  simp only [tiltWeight,mul_add,← mul_div_assoc,sum_add_distrib,← sum_div,← sum_mul]
  simp_rw [mul_left_comm (unitProbe hd f _) (23/40),← mul_sum,tilt_preserve hd hs hc]
  field_simp
  ring

#print axioms TiltData.pos
#print axioms TiltData.bounds
#print axioms TiltData.miss
#print axioms tilt_unseen

end ZwsAudit.PrimeMark
end
