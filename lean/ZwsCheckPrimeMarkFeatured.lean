import ZwsCheckPrimeMarkClusterValue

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

def tagged (k : ℕ) (b : Signature) : Prop := b.1 = ∅ ∧ b.2.card = k
def featured (n l j h k : ℕ) := (allKeys n l j h k).filter (tagged k)
def excessSet (n l j u : ℕ) := bin n l j \ cluster n l j u
def reward (n l j h k u : ℕ) := loadAt n l h k (cluster n l j u)
def costAt (n l j h k u : ℕ) (b : Signature) := -loadAt n l h k (excessSet n l j u) b

lemma featured_active (hk : 0 < k) (n l j h : ℕ) :
    featured n l j h k ⊆ (allKeys n l j h k).erase silent := by
  intro b hb
  have hh := mem_filter.mp hb
  refine mem_erase.mpr ⟨?_,hh.1⟩
  rintro rfl
  have ht := hh.2.2
  simp [silent] at ht
  omega

lemma label_on_cluster (hy : 65536 ≤ cut n 6) (hj : 6 ≤ j) (hz : 1 ≤ cut n j)
    (hu : u ≤ 15*l) (hp : p ∈ cluster n l j u) (h : ℕ) :
    menu (baseCut n l) h p = ∅ := by
  have ht := (cluster_info hy hj hz hu hp).2
  have hx : node n (primaryLevel l) p := node_at (full n) (cluster_sub n l j u hp) false
  have he : marked (baseCut n l) p = ∅ := by
    refine eq_empty_of_forall_notMem fun r hr => ?_
    obtain ⟨ha,hd,hle⟩ := (small_mem hx.1).mp hr
    exact (ht r ha hd).not_ge (hle.trans (cut_dec n (gate_ge l)))
  rw [menu,he,fewest_empty]

lemma dull_sub (hy : 65536 ≤ cut n 6) (hj : 6 ≤ j) (hz : 1 ≤ cut n j)
    (hu : u ≤ 15*l) (hb : h+k ≤ l) :
    (cluster n l j u).filter (fun p => ¬ tagged k (basket n l p h k)) ⊆ skipped n l u := by
  intro p hp
  obtain ⟨ha,hh⟩ := mem_filter.mp hp
  apply skipped_sub ha
  by_contra! ht
  refine hh ⟨label_on_cluster hy hj hz hu ha h,?_⟩
  change (fewest k (marked (baseCut n l) (n-p))).card = k
  rw [fewest_len,min_eq_left (le_trans (by omega : k ≤ l) ht)]

lemma cluster_partition (n l j h k u : ℕ) (b : Signature) :
    reward n l j h k u b - costAt n l j h k u b = loadAt n l h k (bin n l j) b := by
  rw [costAt,sub_neg_eq_add,add_comm,reward,loadAt,loadAt,loadAt]
  have hs : fiber n l h k (cluster n l j u) b ⊆ fiber n l h k (bin n l j) b :=
    filter_subset_filter _ (cluster_sub n l j u)
  have he : fiber n l h k (excessSet n l j u) b =
      fiber n l h k (bin n l j) b \ fiber n l h k (cluster n l j u) b := by
    ext p
    unfold fiber excessSet
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    tauto
  rw [he,sum_sdiff hs]

#print axioms featured_active
#print axioms label_on_cluster
#print axioms dull_sub
#print axioms cluster_partition

end ZwsAudit.PrimeMark
end
