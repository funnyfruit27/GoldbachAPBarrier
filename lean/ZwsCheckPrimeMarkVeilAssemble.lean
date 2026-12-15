import ZwsCheckPrimeMarkVeilLaw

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

lemma raw_tracks (h : BandData n α θ m) {𝒟 : ℕ → Prop}
    (hs : ∀ d : ℕ, 1 ≤ d → 𝒟 d → ShelfTest n α θ m d)
    (L b c : ℝ) : Tracks 𝒟 L (fun x => coupledRaw n α θ m
      (L*unitFraction (lawMod n α))⁻¹ b c x * unitFlag x) := by
  refine ⟨fun x hx => by simp [unitFlag,hx],?_⟩
  intro d _ hd hc f
  rw [chance_units]
  refine Eq.trans ?_ (raw_unit_uniform h hd (hs d (NeZero.pos d) hc) (L*unitFraction (lawMod n α))⁻¹ b c f)
  let a := (L*unitFraction (lawMod n α))⁻¹
  let g (x : ZMod (lawMod n α)) := coupledRaw n α θ m a b c x * f (ZMod.castHom hd (ZMod d) x)
  refine Eq.trans ?_ (sum_unit_only g)
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : IsUnit x <;> simp [unitFlag,hx,g,a]

def makeSiftLaw (h : BandData n α θ m) {𝒟 : ℕ → Prop} (h1 : 𝒟 1)
    (hs : ∀ d : ℕ, 1 ≤ d → 𝒟 d → ShelfTest n α θ m d)
    (hl : 1 ≤ L*unitFraction (lawMod n α)) (ht : 1 ≤ T*unitFraction (lawMod n α))
    (hc : |C| ≤ (L*unitFraction (lawMod n α))⁻¹ + (T*unitFraction (lawMod n α))⁻¹ - 1) :
    SiftLaw n (lawMod n α) L T 𝒟 where
  weight := coupledRaw n α θ m (L*unitFraction (lawMod n α))⁻¹ (T*unitFraction (lawMod n α))⁻¹ C
  bounds := coupledRaw_bound h (inv_le_one_of_one_le₀ hl) (inv_le_one_of_one_le₀ ht) hc
  total := by
    simpa only [mul_one,sum_const,card_univ,ZMod.card,nsmul_eq_mul] using
      raw_uniform h (one_dvd (lawMod n α)) (hs 1 le_rfl h1) (L*unitFraction (lawMod n α))⁻¹
        (T*unitFraction (lawMod n α))⁻¹ C (fun _ => 1)
  raw := fun d _ hd hx f => raw_uniform h hd (hs d (NeZero.pos d) hx) _ _ _ f
  left := raw_tracks h hs _ _ _
  right := by
    simp_rw [coupledRaw_swap]
    exact raw_tracks h hs _ _ _

lemma makeSiftLaw_joint (h : BandData n α θ m) {𝒟 : ℕ → Prop} (h1 : 𝒟 1)
    (hs : ∀ d : ℕ, 1 ≤ d → 𝒟 d → ShelfTest n α θ m d)
    (hl : 1 ≤ L*unitFraction (lawMod n α)) (ht : 1 ≤ T*unitFraction (lawMod n α))
    (hc : |C| ≤ (L*unitFraction (lawMod n α))⁻¹ + (T*unitFraction (lawMod n α))⁻¹ - 1) :
    (makeSiftLaw h h1 hs hl ht hc).jointMass =
      ((L*unitFraction (lawMod n α))⁻¹ + (T*unitFraction (lawMod n α))⁻¹ - 1 - C) *
        (L*unitFraction (lawMod n α)*(T*unitFraction (lawMod n α))*pairFactor n (lawMod n α)) := by
  rw [SiftLaw.jointMass,SiftLaw.avg,← spot_value,← mul_div_assoc,spotCount,sum_mul,mul_sum]
  refine congrArg (· / (lawMod n α:ℝ)) (sum_congr rfl fun x _ => ?_)
  simp only [makeSiftLaw,siftMark,doubleSpot,unitFlag]
  split_ifs with hx hy
  · rw [coupledRaw_on_both h hx hy]
    ring
  all_goals ring

#print axioms raw_tracks
#print axioms makeSiftLaw_joint

end ZwsAudit.PrimeMark
end
