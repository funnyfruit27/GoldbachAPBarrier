import ZwsCheckPrimeMarkTiltCell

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

variable [NeZero M] {𝒟 : ℕ → Prop} {B : ℕ → ℝ}

structure BiasBounds (M : ℕ) (C : ℝ) (B : ℕ → ℝ) : Prop where
  pos : 0 < C
  all : ∀ t, 0 ≤ B t ∧ B t ≤ C
  clear : ∀ t, Sieve.survives M.primeFactors t → B t ≤ C/2

omit [NeZero M] in
lemma tilt_bounds (hs : U ⊆ M.primeFactors) (h : TiltData n U) :
    BiasBounds M (159/100) (tiltWeight n U) := by
  refine ⟨by norm_num,h.bounds,?_⟩
  intro t ht
  exact (h.miss (fun p hp => ht p (hs hp))).trans (by norm_num)

lemma BiasBounds.rates (h : BiasBounds M C B) (hl : C ≤ L*unitFraction M)
    (n : ℕ) (x : ZMod M) :
    0 ≤ tiltChance n B L x ∧ tiltChance n B L x ≤ 1 ∧
    (IsUnit ((n:ZMod M)-x) → tiltChance n B L x ≤ 1/2) := by
  obtain ⟨h1,h2⟩ := h.all ((n:ZMod M)-x).val
  have h3 := h.pos.trans_le hl
  rw [tiltChance,markChance]
  split
  · refine ⟨by positivity,?_,?_⟩
    · rw [inv_mul_le_iff₀ h3,mul_one]
      exact h2.trans hl
    intro hy
    rw [inv_mul_le_iff₀ h3]
    have h5 := h.clear _ ((isUnit_survival _).mp hy)
    linarith
  simp

lemma tilt_box (h : BiasBounds M C B) (hl : C ≤ L*unitFraction M)
    (ht : C ≤ T*unitFraction M) (n : ℕ) (x : ZMod M) :
    tiltChance n B L x + tiltChance n B T ((n:ZMod M)-x) ≤ 1 := by
  obtain ⟨_,h1,h2⟩ := h.rates hl n x
  obtain ⟨_,h3,h4⟩ := h.rates ht n ((n:ZMod M)-x)
  by_cases hx : IsUnit x
  · by_cases hy : IsUnit ((n:ZMod M)-x)
    · rw [sub_sub_cancel] at h4
      linarith only [h2 hy,h4 hx]
    simpa [tiltChance,markChance,hy] using h1
  simpa [tiltChance,markChance,hx] using h3

def disjointLaw (hi : Invisible n M 𝒟 B) (h : BiasBounds M C B)
    (hl : C ≤ L*unitFraction M) (ht : C ≤ T*unitFraction M) :
    ShortLaw n M L T 𝒟 where
  first := tiltChance n B L
  second := tiltChance n B T
  both _ := 0
  left := tilt_tracks hi L
  right := tilt_tracks hi T
  box x := ⟨le_rfl,(h.rates hl n x).1,(h.rates ht n _).1,by rw [add_zero];exact tilt_box h hl ht n x⟩

#print axioms tilt_bounds
#print axioms BiasBounds.rates
#print axioms tilt_box

end ZwsAudit.PrimeMark
end
