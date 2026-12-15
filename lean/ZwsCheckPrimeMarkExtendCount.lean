import ZwsCheckPrimeMarkExtendSpan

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

lemma projection_error (B m p X : ℕ) :
    divides m (B-p) * factor X p - partialLocal B m X =
      block X (fun d => Coupled.delta B m d p) := by
  rw [factor,partialLocal,block_scale,block_sub]
  apply congrArg (block X)
  funext d
  simp only [divides,Coupled.delta,pairMask]
  split_ifs <;> simp_all

def adjusted (n Q K r q : ℕ) := testCost n Q + n * spill n K r q

lemma adjusted_nn (n Q K r q : ℕ) : 0 ≤ adjusted n Q K r q := by
  have := spill_nn n K r q
  unfold adjusted testCost
  positivity

lemma counted_long (h : Ready n Q C T) (hw : Frame n a b)
    (hs : Span Q K r q e d) (hb : n ≤ B) (hB : B ≡ n [MOD d])
    (hx : Q ≤ X) (hy : X ≤ 8*Q) :
    stable a b (fun p => divides (e.lcm d) (B-p) * factor X p - localMass B (e.lcm d))
      (adjusted n Q K r q) := by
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
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hl (spill_nn ..)))

lemma counted_profile (h : Ready n Q C T) (hw : Frame n a b)
    (hs : Span Q K r q e d) (hb : n ≤ B) (hB : B ≡ n [MOD d]) :
    stable a b (fun p => divides (e.lcm d) (B-p) * profile Q p - localMass B (e.lcm d))
      (toll n * adjusted n Q K r q) := by
  have hx : Q ≤ 8*Q := by omega
  have h1 := counted_long h hw hs hb hB le_rfl hx
  have h2 := counted_long h hw hs hb hB hx le_rfl
  have h3 := h1.interpolate (ascending hw.ab.2.2) h2 (adjusted_nn ..)
    h.pos h.startQ h.Qle
  simp only [blend_affine,id_eq] at h3
  exact h3

#print axioms projection_error
#print axioms adjusted_nn
#print axioms counted_long
#print axioms counted_profile

end ZwsAudit.PrimeMark
end
