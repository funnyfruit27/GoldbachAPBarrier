import ZwsCheckPrimeMarkTiltBand
import ZwsCheckPrimeMarkTiltLog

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

lemma band_one (hn : 1 ≤ n) (hd : 1 ≤ d) (hh : d ≤ powerAt n α) :
    TouchOne d (tiltBand n α) := by
  intro p hp hpd q hq hqd
  by_contra hne
  obtain ⟨hr,h1,_⟩ := tiltBand_prime hp
  obtain ⟨hs,h2,_⟩ := tiltBand_prime hq
  have ht := ((Nat.coprime_primes hr hs).mpr hne).mul_dvd_of_dvd_of_dvd hpd hqd
  have hu : ((p*q:ℕ):ℝ) ≤ (n:ℝ)^α := by
    refine le_trans ?_ (Nat.floor_le (by positivity))
    exact_mod_cast (Nat.le_of_dvd hd ht).trans hh
  rw [Nat.cast_mul] at hu
  have hv := mul_lt_mul_of_pos_right h1 (by exact_mod_cast hs.pos : (0:ℝ)<q)
  have hw := mul_lt_mul_of_pos_left h2 (by positivity : 0 < (n:ℝ)^(α/2))
  rw [← Real.rpow_add (by positivity : 0 < (n:ℝ)),add_halves] at hw
  exact hu.not_gt (hw.trans hv)

lemma band_mass (hh : 100 ≤ powerAt n (α/2)) (hp : p ∈ tiltBand n α) :
    0 ≤ localMass n p ∧ localMass n p ≤ 1/100 := by
  obtain ⟨h1,h2,_⟩ := tiltBand_prime hp
  have hu : powerAt n (α/2) < p := (Nat.floor_lt (by positivity : 0 ≤ (n:ℝ)^(α/2))).mpr h2
  have hx : (101:ℝ) ≤ p := by exact_mod_cast (by omega : 101 ≤ p)
  rw [mass_prime n h1]
  split
  · norm_num
  have ht : (0:ℝ)<p-1 := by linarith
  rw [one_div]
  exact ⟨by positivity,(inv_le_inv₀ ht (by norm_num)).mpr (by linarith)⟩

structure TiltData (n : ℕ) (U : Finset ℕ) : Prop where
  floor : 499/1000 ≤ Sieve.density (localMass n) U
  low : 17/25 ≤ ∑ p ∈ U, localMass n p
  high : (∑ p ∈ U, localMass n p) ≤ 1

theorem tilt_data (ha : 0 < α) :
    ∀ᶠ n : ℕ in atTop, Even n → TiltData n (tiltBand n α) := by
  filter_upwards [tiltBand_limit ha (by norm_num : (0:ℝ)<1/1000),power_ge (half_pos ha) 100]
    with n h hh ev
  have ht := tilt_sum (fun p hp => band_mass hh hp) (h ev)
  exact ⟨by linarith only [(abs_lt.mp (h ev)).1],ht.1,ht.2⟩

#print axioms band_one
#print axioms band_mass
#print axioms tilt_data

end ZwsAudit.PrimeMark
end
