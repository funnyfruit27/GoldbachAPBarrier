import ZwsCheckTwinsFlow

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma foot_inj (h : ℕ) : Set.InjOn (foot h) (stem h) := by
  refine (show StrictMonoOn (foot h) (stem h) from ?_).injOn
  intro a ha b hb hab
  have ha' := (mem_Ioc.mp ha).2
  have hb' := (mem_Ioc.mp hb).2
  have hh : 0 < (b-a)*(2*h-(a+b)) := Nat.mul_pos (by omega) (by omega)
  unfold foot
  have he : (b-a)*(2*h-(a+b)) + a*(2*h-a) = b*(2*h-b) := by
    zify [show a ≤ b by omega,show a+b ≤ 2*h by omega,show a ≤ 2*h by omega,show b ≤ 2*h by omega]
    ring
  omega

def lineSieve (h m c z : ℕ) : BoundingSieve :=
  {goldbachSieve h z with
   support := (path h m c).image (foot h)
   totalMass := (h:ℝ)/m}

theorem same_G (h m c z : ℕ) : selbergG (lineSieve h m c z) z = selbergG (goldbachSieve h z) z := rfl

lemma lower_image {P : ℕ → Prop} [DecidablePred P] (hV : V ⊆ stem h) :
    (((V.image (foot h)).filter P).card:ℝ) = ((V.filter (fun p => P (foot h p))).card:ℝ) := by
  rw [filter_image, card_image_of_injOn]
  exact (foot_inj h).mono (show (↑(V.filter (fun p => P (foot h p))) : Set ℕ) ⊆ stem h from
    fun _ hp => hV (mem_filter.mp hp).1)

theorem full_mult (h z d : ℕ) : (goldbachSieve h z).multSum d =
    (((stem h).filter (d ∣ foot h ·)).card:ℝ) := by
  rw [multSum_eq_card_of_weights_one (fun _ => rfl)]
  have hs : (goldbachSieve h z).support = (stem h).image (foot h) := by
    have he : Icc 1 h = stem h := by ext;rw [stem,mem_Icc,mem_Ioc];omega
    change (Icc 1 h).image (foot h) = _
    rw [he]
  rw [hs]
  exact lower_image (Subset.refl (stem h))

theorem line_mult (h m c z d : ℕ) : (lineSieve h m c z).multSum d =
    (((path h m c).filter (d ∣ foot h ·)).card:ℝ) := by
  rw [multSum_eq_card_of_weights_one (fun _ => rfl)]
  exact lower_image (P:=fun p => d ∣ p)
    (show path h m c ⊆ stem h from filter_subset ..)

#print axioms same_G
#print axioms full_mult
#print axioms line_mult

end ZwsAudit.Twins
end
