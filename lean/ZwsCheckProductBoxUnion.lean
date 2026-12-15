import ZwsCheckProductBoxUniq

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.ProductBox
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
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
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def packetAt (y r s : ℕ) :=
  (ZwsAudit.box (partAt y r s)).image (fun t => r*s*t)

def firstAt (y r : ℕ) := (sliceAt y 11).biUnion (packetAt y r)

lemma first_count (hy : 10 ≤ y) (hr : r ∈ sliceAt y 9) :
    (firstAt y r).card = ∑ s ∈ sliceAt y 11, (ZwsAudit.box (partAt y r s)).card := by
  have hh : Set.PairwiseDisjoint (↑(sliceAt y 11)) (packetAt y r) := by
    intro s hs a ha hne
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    obtain ⟨b,hb,he⟩ := mem_image.mp hq
    exact hne (canonical hy ⟨hr,hs,ht⟩ ⟨hr,ha,hb⟩ he.symm).2.1
  rw [firstAt,card_biUnion hh]
  refine sum_congr rfl fun s hs => card_image_of_injOn ?_
  intro t ht b hb he
  exact (canonical hy ⟨hr,hs,ht⟩ ⟨hr,hs,hb⟩ he).2.2

theorem count_pool (hy : 10 ≤ y) :
    (pool y).card =
      ∑ r ∈ sliceAt y 9, ∑ s ∈ sliceAt y 11, (ZwsAudit.box (partAt y r s)).card := by
  have hh : Set.PairwiseDisjoint (↑(sliceAt y 9)) (firstAt y) := by
    intro r hr a ha hne
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨s,hs,ht⟩ := mem_biUnion.mp hp
    obtain ⟨b,hb,hc⟩ := mem_biUnion.mp hq
    obtain ⟨t,h1,rfl⟩ := mem_image.mp ht
    obtain ⟨c,h2,he⟩ := mem_image.mp hc
    exact hne (canonical hy ⟨hr,hs,h1⟩ ⟨ha,hb,h2⟩ he.symm).1
  change ((sliceAt y 9).biUnion (firstAt y)).card = _
  rw [card_biUnion hh]
  exact sum_congr rfl fun _ hr => first_count hy hr

#print axioms first_count
#print axioms count_pool

end ZwsAudit.ProductBox
end
