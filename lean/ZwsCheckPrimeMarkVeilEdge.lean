import ZwsCheckPrimeMarkVeilScale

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

def ForcesAt (n M : ℕ) [NeZero M] (L T β ε : ℝ) :=
  Nonempty (ShortLaw n M L T (levelTests n β)) ∧
  ∀ w : ShortLaw n M L T (levelTests n β), (1-ε)*sigma n < w.jointMass

lemma uniform_force (hn : 1 ≤ n) (ev : Even n) (hb : 1/2 ≤ β)
    (he : 0 < ε) (hu : ε ≤ 1) (hg : 1/4 < guardSave n α (1/4))
    (hs : sigma n ≤ (1+ε/4)*pairFactor n (lawMod n α))
    (hl : L * unitFraction (lawMod n α) ∈ Set.Icc (1:ℝ) (1+ε/16))
    (ht : T * unitFraction (lawMod n α) ∈ Set.Icc (1:ℝ) (1+ε/16)) :
    ForcesAt n (lawMod n α) L T β ε := by
  obtain ⟨w₀,_⟩ := joint_exists ev hl.1 ht.1
  refine ⟨⟨w₀.short _⟩,fun w => ?_⟩
  have hx : ∀ d : ℕ, 1 ≤ d → d ≤ powerAt n (1/4)*powerAt n (1/4) → levelTests n β d :=
    fun _ _ hd => (hd.trans (guard_square hn)).trans
      (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ (n:ℝ)) hb))
  rw [guardSave_eq ev] at hg
  refine (near_product he hu (factor_pos ev (law_pos n α)) hs).trans_le
    (guard_strength ev (power_one hn (by norm_num)) hx w hl.1 ht.1
      (by linarith : 0 ≤ 1-ε/2) ?_)
  linarith only [near_inv he hl.1 hl.2,near_inv he ht.1 ht.2,
    mul_le_mul_of_nonneg_left hg.le he.le]

/-- Arbitrarily close to the entire expected main term in the uniform-raw model,
    compared to exact zero with the same short tests in the deterministic sift model. -/
theorem split_edge (hb : 1/2 ≤ β) (hu : β < mertensEdge) (he : 0 < ε) (hv : ε ≤ 1) :
    ∃ α, β < α ∧ α < mertensEdge ∧
      ∀ᶠ n : ℕ in atTop, Even n →
        (∀ d ∈ Icc 1 (powerAt n β), d ∣ lawMod n α) ∧
        ∀ p ∈ central n,
          ForcesAt n (lawMod n α) (log p) (log (n-p:ℕ)) β ε ∧
          CanSift n (lawMod n α) (log p) (log (n-p:ℕ)) (levelTests n β) ∧
          siftMark (log p) (p:ZMod (lawMod n α)) = ZwsAudit.theta p ∧
          siftMark (log (n-p:ℕ)) ((n:ZMod (lawMod n α))-(p:ZMod (lawMod n α))) =
            ZwsAudit.theta (n-p) := by
  obtain ⟨α,ha,ht,h1,h2⟩ := choose_near hu he
  have hp : 0 < α := by linarith only [hb,ha]
  have h3 : 1/4 < (1/4)*lawScale α := by linarith only [h1]
  refine ⟨α,ha,ht,?_⟩
  filter_upwards [near_zone hp h1 h2,guard_save hp (by norm_num) (by linarith only [ha,hb]) h3,
    sift_all (by linarith only [hb]) ha,integer_marks (hb.trans ha.le) (ht.trans edge_interval.2),
    eventually_ge_atTop 1] with n hz hg hS hi hn ev
  refine ⟨fun _ hd => level_dvd hn ha.le (mem_Icc.mp hd).1 (mem_Icc.mp hd).2,?_⟩
  intro p hp'
  obtain ⟨hA,hB,hC⟩ := hz ev
  obtain ⟨hl,hr⟩ := hC p (by rw [Coupled.central_eq hn] at hp';exact hp')
  have hh : 1+ε/16 ≤ 10/9 := by linarith only [hv]
  exact ⟨uniform_force hn ev hb he hv (hg ev) hB hl hr,
    hS ev _ _ ⟨hl.1,hl.2.trans hh⟩ ⟨hr.1,hr.2.trans hh⟩ hA,(hi p hp').2.2⟩

#print axioms uniform_force
#print axioms split_edge

end ZwsAudit.PrimeMark
end
