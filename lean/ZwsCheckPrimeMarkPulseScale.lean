import ZwsCheckPrimeMarkPulseBound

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

def waveEdge := 3 * exp (-Real.eulerMascheroniConstant) / 4

lemma wave_edge : tiltPower < waveEdge ∧ waveEdge < 2*cutEdge := by
  rw [tiltPower,waveEdge,cutEdge]
  constructor <;> linarith only [exp_pos (-Real.eulerMascheroniConstant)]

theorem wave_two_fifths : 2/5 < waveEdge := by
  have h := tilt_third
  rw [tiltPower] at h
  rw [waveEdge]
  linarith

lemma wave_bias_bound (ha : 0 < α) (m : ℕ) (hc : 4/3 < C) :
    ∀ᶠ n : ℕ in atTop, Even n → BiasBounds (lawMod n α) C (waveBias n α m) := by
  have he : 0 < min 1 (C-4/3) := lt_min zero_lt_one (sub_pos.mpr hc)
  filter_upwards [wave_bound ha m he] with n h ev
  refine ⟨by linarith,?_,?_⟩
  · intro t
    obtain ⟨h1,h2⟩ := abs_le.mp (h ev t).1
    have h3 : min 1 (C-4/3) ≤ 1 := min_le_left _ _
    have h4 : min 1 (C-4/3) ≤ C-4/3 := min_le_right _ _
    rw [waveBias]
    constructor <;> linarith
  intro t ht
  rw [waveBias,(h ev t).2 ht]
  linarith

lemma wave_ready (ha : tiltPower < α) (hb : α < waveEdge) :
    4/3 < lawScale α ∧ lawScale α < 8/5 ∧
    16/25 < 2*lawScale α - lawScale α * lawScale α := by
  have hp : 0 < α := by linarith only [tilt_third,ha]
  have hs : 4/3 < lawScale α := by
    rw [lawScale,lt_div_iff₀ hp]
    unfold waveEdge at hb
    linarith
  have ht : lawScale α < 8/5 := by
    rw [lawScale,div_lt_iff₀ hp]
    unfold tiltPower at ha
    linarith
  refine ⟨hs,ht,?_⟩
  linarith only [mul_pos (sub_pos.mpr ht) (by linarith : 0 < lawScale α - 2/5)]

#print axioms wave_edge
#print axioms wave_two_fifths
#print axioms wave_bias_bound
#print axioms wave_ready

end ZwsAudit.PrimeMark
end
