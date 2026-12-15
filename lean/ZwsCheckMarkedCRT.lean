import ZwsCheckMarkedEntry

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma counted_mask (h : Ready n Q C T) (hw : Frame n a b) (hB : n ≤ B)
    (hd : 1 ≤ d) (hx : d ≤ X) (hy : X ≤ 8*Q) :
    stable a b (fun p => divides d (B-p) * factor X p - localMass B d) (testCost n Q) := by
  intro j ha hj
  simp_rw [test_exact hd hx]
  rw [block_swap X (Ioc a j) (fun p e => Coupled.delta B d e p)]
  exact (block_bound h.pos (hy.trans h.limit) (by norm_num : (0:ℝ) ≤ 2)
    (fun _ he => crt_count hd (mem_Icc.mp he).1 ha (hj.trans (hw.ab.2.2.trans hB)))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hy)
      (sq_nonneg _)) (by norm_num))

def jointCost (n Q : ℕ) := (toll n * testCost n Q) * (2 * log n)

lemma joint_nn (n Q : ℕ) : 0 ≤ jointCost n Q := by
  have := env_nn n
  have := log_nn n
  unfold jointCost toll testCost
  positivity

theorem counted (h : Ready n Q C T) (hw : Frame n a b) (hB : n ≤ B)
    (hd : 1 ≤ d) (hu : d ≤ Q) (hnc : ¬B.Coprime d) :
    stable a b (fun p => divides d (B-p) * baseValue n Q p) (jointCost n Q) := by
  have hx : Q ≤ 8*Q := by omega
  have h1 := counted_mask h hw hB hd hu hx
  have h2 := counted_mask h hw hB hd (hu.trans hx) le_rfl
  have h3 := h1.interpolate (ascending hw.ab.2.2) h2 (by unfold testCost;positivity)
    h.pos h.startQ h.Qle
  simp only [blend_affine,id_eq] at h3
  simp only [localMass,ite_eq_right hnc,sub_zero] at h3
  have h4 : 0 ≤ 49 * envelope n * testCost n Q := by
    have := env_nn n; unfold testCost; positivity
  have h5 := descending n b h4 h3
  simp only [baseValue,← mul_assoc,profile,jointCost,toll]
  simp only [← mul_assoc] at h5
  exact h5

lemma general_crt (hp : p ≤ n) (hB : n ≤ B) (he : e ∣ B) (hd : B ≡ n [MOD d]) :
    divides (e.lcm d) (B-p) = divides e p * divides d (n-p) := by
  have hx : e.lcm d ∣ B-p ↔ e ∣ p ∧ d ∣ n-p := by
    rw [← Nat.modEq_iff_dvd' (hp.trans hB),← Nat.modEq_and_modEq_iff_modEq_lcm,
      ← Nat.modEq_zero_iff_dvd,← Nat.modEq_iff_dvd' hp]
    have h0 := Nat.modEq_zero_iff_dvd.mpr he
    exact and_congr ⟨fun h => h.trans h0,fun h => h.trans h0.symm⟩
      ⟨fun h => h.trans hd,fun h => h.trans hd.symm⟩
  simp only [divides,hx]
  split_ifs <;> simp_all

#print axioms counted
#print axioms general_crt

end ZwsAudit.Marked
end
