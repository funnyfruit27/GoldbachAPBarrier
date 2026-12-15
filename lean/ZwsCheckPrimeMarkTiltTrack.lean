import ZwsCheckPrimeMarkTiltWeights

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

variable [NeZero M] {𝒟 : ℕ → Prop}

def Tracks (𝒟 : ℕ → Prop) (L : ℝ) (a : ZMod M → ℝ) : Prop :=
  (∀ x, ¬ IsUnit x → a x = 0) ∧ ∀ (d : ℕ) [NeZero d] (hd : d ∣ M), 𝒟 d →
    ∀ f : ZMod d → ℝ,
      (∑ x : ZMod M, a x * f (ZMod.castHom hd (ZMod d) x)) =
        ∑ x : ZMod M, markChance L x * f (ZMod.castHom hd (ZMod d) x)

lemma track_plain (𝒟 : ℕ → Prop) (L : ℝ) (M : ℕ) [NeZero M] :
    Tracks 𝒟 L (markChance (M:=M) L) :=
  ⟨fun _ h => ite_eq_right h,fun _ _ _ _ _ => rfl⟩

def tiltChance (n : ℕ) (B : ℕ → ℝ) (L : ℝ) (x : ZMod M) : ℝ :=
  markChance L x * B ((n:ZMod M)-x).val

lemma chance_units (L : ℝ) (f : ZMod M → ℝ) :
    (∑ x : ZMod M, markChance L x * f x) =
      (L*unitFraction M)⁻¹ * ∑ u : (ZMod M)ˣ, f u := by
  rw [← sum_unit_only]
  simp only [markChance,mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]

def Invisible (n M : ℕ) [NeZero M] (𝒟 : ℕ → Prop) (B : ℕ → ℝ) :=
  ∀ (d : ℕ) [NeZero d] (hd : d ∣ M), 𝒟 d → ∀ f : ZMod d → ℝ,
    (∑ u, unitProbe hd f u * B (twinVal n u)) = (∑ u, unitProbe hd f u)

lemma tilt_tracks {B : ℕ → ℝ} (h : Invisible n M 𝒟 B) (L : ℝ) :
    Tracks 𝒟 L (tiltChance (M:=M) n B L) := by
  refine ⟨fun x hx => by rw [tiltChance,markChance,ite_eq_right hx,zero_mul],?_⟩
  intro d _ hd hc f
  have h1 (x : ZMod M) :
      tiltChance n B L x * f (ZMod.castHom hd (ZMod d) x) =
      markChance L x * (f (ZMod.castHom hd (ZMod d) x)*B ((n:ZMod M)-x).val) := by
    rw [tiltChance,mul_assoc,mul_comm (B _)]
  simp only [h1]
  rw [chance_units L (fun x => f (ZMod.castHom hd (ZMod d) x)*
    B ((n:ZMod M)-x).val),chance_units L (fun x => f (ZMod.castHom hd (ZMod d) x))]
  exact congrArg ((L * unitFraction M)⁻¹ * ·) (h d hd hc f)

lemma Tracks.blend {a b : ZMod M → ℝ} (ha : Tracks 𝒟 L a) (hb : Tracks 𝒟 L b)
    (Z : ℝ) : Tracks 𝒟 L (fun x => (1-Z)*a x + Z*b x) := by
  refine ⟨fun x hx => by simp [ha.1 x hx,hb.1 x hx],?_⟩
  intro d _ hd hc f
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,ha.2 d hd hc f,hb.2 d hd hc f]
  ring

#print axioms track_plain
#print axioms chance_units
#print axioms tilt_tracks
#print axioms Tracks.blend

end ZwsAudit.PrimeMark
end
