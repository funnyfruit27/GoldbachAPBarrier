import ZwsCheckPrimeMarkBandPool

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

lemma band_limit (ha : activeWindow n y) :
    y^30 ∈ Icc 1 (powerAt n (15/32)) := by
  have hi : (1:ℝ) ≤ y := by exact_mod_cast (le_trans (by decide : 1 ≤ 10) ha.1)
  have hu : (y:ℝ)^64 ≤ n := by exact_mod_cast ha.2.1
  refine mem_Icc.mpr ⟨Nat.one_le_pow _ _ (le_trans (by decide) ha.1),Nat.le_floor ?_⟩
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hu (by norm_num : (0:ℝ) ≤ 15/32))
  rw [Nat.cast_pow,← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg y)]
  exact Real.rpow_le_rpow_of_exponent_le hi (by norm_num)

def bandSum (n a b y : ℕ) :=
  ∑ p ∈ tunedSet n a b, twoWeight y (n-p) * signedValue n p

theorem band_transfer (g : Global) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ y, activeWindow n y → ∀ a b, Piece n a b →
      |errorAt n a b - bandSum n a b y| ≤ ε * logUnit n A := by
  filter_upwards [double_transfer g (by norm_num : (0:ℝ)<1/4)
    (by norm_num : (15:ℝ)/32<1/2) A he] with n hh ev y hy a b hw
  have ht := hh ev 1 (by simp [powerAt]) _ (band_limit hy)
    (fun _ => 1) (twoRule y) ⟨rfl,fun _ _ => by simp⟩ (mix_ok ..) a b hw
  have hl (p : ℕ) : stencil 1 (fun _ => 1) p = 1 := by
    rw [stencil,Icc_self,sum_singleton]
    simp [divides]
  simp only [doubly,hl,two_apply (le_trans (by decide : 1 ≤ 10) hy.1),one_mul] at ht
  exact ht

def bandExcess (n y : ℕ) :=
  1/4 * capacityAt n + bandSum n (start n) (stop n) y - limitMass n

theorem band_rate (g : Global) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ y, activeWindow n y →
      |bandExcess n y - trueExcess n| ≤ ε * logUnit n A := by
  filter_upwards [band_transfer g A (half_pos he),endpoint_rate A (half_pos he),
    eventually_ge_atTop 1] with n hs ht hn ev y hy
  have hh := hs ev y hy _ _ (full n)
  rw [errorAt,total_pair hn] at hh
  rw [bandExcess,trueExcess,sub_sub_sub_cancel_right,abs_le]
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp (ht ev)]

def BandRoom (A : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, Even n →
    ∃ y, activeWindow n y ∧ δ * logUnit n A < bandExcess n y

theorem band_iff_mass (g : Global) (A : ℕ) : BandRoom A ↔ MassRoom A := by
  constructor <;> rintro ⟨δ,hδ,h⟩ <;> refine ⟨δ/2,half_pos hδ,?_⟩
  · filter_upwards [band_rate g A (half_pos hδ),h] with n hs hh ev
    obtain ⟨y,hy,h1⟩ := hh ev
    linarith only [abs_le.mp (hs ev y hy),h1]
  filter_upwards [band_rate g A (half_pos hδ),h,active_default] with n hs hh hy ev
  exact ⟨_,hy,by linarith only [abs_le.mp (hs ev _ hy),hh ev]⟩

theorem via_band (g : Global) (h : BandRoom A) : Sieve.Original :=
  via_moving g ((moving_iff_true g A).mpr ((band_iff_mass g A).mp h))

#print axioms band_limit
#print axioms band_transfer
#print axioms band_rate
#print axioms band_iff_mass
#print axioms via_band

end ZwsAudit.PrimeMark
end
