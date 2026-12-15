import ZwsCheckPrimeMarkEdgeFlip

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

def twinSet (n : ℕ) := tunedSet n (start n) (stop n)

lemma twin_in (hp : p ∈ twinSet n) : Twins.both n (tunedCut n) p :=
  (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2

lemma twin_reflect (hp : p ∈ twinSet n) : n-p ∈ twinSet n := by
  simp only [twinSet,tunedSet,cleanCore,lowPeak,chosen,arena,mem_filter] at hp
  obtain ⟨⟨⟨⟨h1,h2,h3⟩,h4⟩,h5⟩,h6,h7⟩ := hp
  have ht := h4.2.1
  have hh := Nat.sub_sub_self ht.le
  simp only [twinSet,tunedSet,cleanCore,lowPeak,chosen,arena,mem_filter,hh]
  refine ⟨⟨⟨⟨?_,h3,h2⟩,Twins.flip h4⟩,?_⟩,h7,h6⟩
  · rw [mem_Ioc,Coupled.start,Coupled.stop] at h1 ⊢
    omega
  rw [Twins.peak,hh,max_comm]
  exact h5

lemma twin_symmetry (n : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ twinSet n, f (n-p) = ∑ p ∈ twinSet n, f p := by
  rw [Twins.both_sum (fun _ h => twin_in h)]
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact twin_reflect hq
  intro hp
  exact mem_image.mpr ⟨n-p,twin_reflect hp,Nat.sub_sub_self (twin_in hp).2.1.le⟩

def joint (n : ℕ) (f g : ℕ → ℝ) := ∑ p ∈ twinSet n, f p * g (n-p)

lemma joint_comm (n : ℕ) (f g : ℕ → ℝ) : joint n f g = joint n g f := by
  unfold joint
  rw [← twin_symmetry n (fun p => f p * g (n-p))]
  exact sum_congr rfl fun p hp => by rw [Nat.sub_sub_self (twin_in hp).2.1.le,mul_comm]

#print axioms twin_in
#print axioms twin_reflect
#print axioms twin_symmetry
#print axioms joint_comm

end ZwsAudit.PrimeMark
end
