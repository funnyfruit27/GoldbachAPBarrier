import ZwsCheckPrimeMarkMixedPrice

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

structure DivisorSpan (n Q K r q e d : ℕ) : Prop where
  positive : 1 ≤ Q
  cap : divisorCap n K
  left : 1 ≤ e ∧ r ∣ e
  right : 1 ≤ d ∧ q ∣ d
  qpos : 1 < q
  limits : e ≤ Q ∧ 1 < d ∧ d ≤ q*K
  short : e.lcm d ≤ n

lemma DivisorSpan.modulus (h : DivisorSpan n Q K r q e d) : 1 ≤ e.lcm d :=
  Nat.lcm_pos h.left.1 h.right.1

lemma DivisorSpan.accurate (h : DivisorSpan n Q K r q e d) (hx : Q ≤ X)
    (hB : B ≡ n [MOD d]) :
    |partialLocal B (e.lcm d) X - localMass B (e.lcm d)| ≤ divisorSpill n Q K q :=
  mixed_tail (h.modulus.trans h.short) h.cap (mem_Icc.mpr ⟨h.modulus,h.short⟩)
    h.qpos.le (h.right.2.trans (Nat.dvd_lcm_right ..)) (hB.of_dvd h.right.2) h.positive hx

def mixedAdjusted (n Q K q : ℕ) := testCost n Q + n * divisorSpill n Q K q

lemma mixed_adjusted_nn (n Q K q : ℕ) : 0 ≤ mixedAdjusted n Q K q := by
  have := divisor_nn n Q K q
  unfold mixedAdjusted testCost
  positivity

lemma mixed_rows (h : Ready n Q C T) (hw : Frame n a b)
    (hs : DivisorSpan n Q K r q e d) (hb : n ≤ B) (hB : B ≡ n [MOD d])
    (hx : Q ≤ X) (hy : X ≤ 8*Q) :
    stable a b (fun p => divides (e.lcm d) (B-p) * factor X p - localMass B (e.lcm d))
      (mixedAdjusted n Q K q) := by
  have ht : stable a b (fun p => divides (e.lcm d) (B-p) * factor X p -
      partialLocal B (e.lcm d) X) (testCost n Q) := by
    intro j ha hj
    simp_rw [projection_error]
    rw [block_swap X (Ioc a j) (fun p i => Coupled.delta B (e.lcm d) i p)]
    exact (block_bound h.pos (hy.trans h.limit) (by norm_num : (0:ℝ) ≤ 2)
      (fun _ he => crt_count hs.modulus (mem_Icc.mp he).1 ha
        (hj.trans (hw.ab.2.2.trans hb)))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hy)
        (sq_nonneg _)) (by norm_num))
  have hl : Tune.length a b ≤ (n:ℝ) := by
    rw [Tune.length,Nat.card_Ioc]
    exact Nat.cast_le.mpr ((Nat.sub_le ..).trans hw.ab.2.2)
  exact (ht.change (hs.accurate hx hB)).weaken
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hl (divisor_nn n Q K q)))

lemma mixed_profile (h : Ready n Q C T) (hw : Frame n a b)
    (hs : DivisorSpan n Q K r q e d) (hb : n ≤ B) (hB : B ≡ n [MOD d]) :
    stable a b (fun p => divides (e.lcm d) (B-p) * profile Q p - localMass B (e.lcm d))
      (toll n * mixedAdjusted n Q K q) := by
  have hx : Q ≤ 8*Q := by omega
  have h1 := mixed_rows h hw hs hb hB le_rfl hx
  have h2 := mixed_rows h hw hs hb hB hx le_rfl
  have h3 := h1.interpolate (ascending hw.ab.2.2) h2 (mixed_adjusted_nn ..)
    h.pos h.startQ h.Qle
  simp only [blend_affine,id_eq] at h3
  exact h3

#print axioms DivisorSpan
#print axioms DivisorSpan
#print axioms mixed_adjusted_nn
#print axioms mixed_rows
#print axioms mixed_profile

end ZwsAudit.PrimeMark
end
