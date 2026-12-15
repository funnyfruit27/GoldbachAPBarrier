import ZwsCheckTwinsUpper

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

def both (n z p : ℕ) := 0 < p ∧ p < n ∧ beyond z p ∧ beyond z (n-p)

theorem joint_split (hh : 1 ≤ h) (hz : 4 ≤ z) (hm : 1 ≤ m) (hr : beyond z m)
    (hg : ∀ p ∈ U, both (2*h) z p) (ha : ∀ p ∈ U, p ≡ c [MOD m]) (hc : c < m) :
    (U.card:ℝ) ≤ rate (2*h) z m := by
  let A := U.filter fun p => p ≤ h
  let B := U.filter fun p => ¬p ≤ h
  have he : A.card + B.card = U.card := card_filter_add_card_filter_not (fun p => p ≤ h)
  have h1 : (A.card:ℝ) ≤ rate (2*h) z m / 2 := by
    refine half_window (c:=c) hh hz hm hr ?_ (fun p hp => (hg p (mem_filter.mp hp).1).2.2)
    intro p hp
    obtain ⟨hh',hl⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hg p hh').1,hl⟩,ha p hh'⟩
  have h2 : (B.card:ℝ) ≤ rate (2*h) z m / 2 := by
    refine upper_half hh hz hm hr ?_ (fun p hp => ha p (mem_filter.mp hp).1)
      (fun p hp => (hg p (mem_filter.mp hp).1).2.2) hc
    intro p hp
    obtain ⟨hh',hl⟩ := mem_filter.mp hp
    exact mem_Ioo.mpr ⟨lt_of_not_ge hl,(hg p hh').2.1⟩
  rw [← he,Nat.cast_add]
  linarith only [h1,h2]

theorem progression (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ z) (hm : 1 ≤ m) (hr : beyond z m)
    (hg : ∀ p ∈ U, both n z p) (ha : ∀ p ∈ U, p ≡ c [MOD m]) :
    (U.card:ℝ) ≤ 16*sigma n*n/(m * log z ^ 2) + 10*(z:ℝ)^4 := by
  obtain ⟨h,he⟩ := ev
  rw [← two_mul] at he
  subst n
  exact joint_split (by omega) hz hm hr hg (fun p hp => (ha p hp).trans (Nat.mod_modEq c m).symm)
    (Nat.mod_lt c hm)

theorem multiple (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ z) (hm : 1 ≤ m)
    (hg : ∀ p ∈ U, both n z p) (ha : ∀ p ∈ U, m ∣ p) :
    (U.card:ℝ) ≤ 16*sigma n*n/(m * log z ^ 2) + 10*(z:ℝ)^4 := by
  rcases U.eq_empty_or_nonempty with h|⟨p,hp⟩
  · have hs := zero_le_one.trans (sigma_ge hn ev)
    rw [h,card_empty,Nat.cast_zero]
    positivity
  exact progression hn ev hz hm (fun r hr hd => (hg p hp).2.2.1 r hr (dvd_trans hd (ha p hp)))
    hg (fun _ hx => Nat.modEq_zero_iff_dvd.mpr (ha _ hx))

#print axioms joint_split
#print axioms progression
#print axioms multiple

end ZwsAudit.Twins
end
