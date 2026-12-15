import ZwsCheckPrimeMarkGridRecover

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

def gridResidue (n : ℕ) (w : ℕ → ℝ) {d : ℕ} (a : ZMod d) :=
  ∑ p ∈ central n, if (p:ZMod d) = a then w p else 0

def gridReadout (n : ℕ) (w : ℕ → ℝ) (b : GridRead Q) :=
  ∑ p ∈ central n, w p * b.val p

lemma readout_eq (n : ℕ) (w : ℕ → ℝ) (b : GridRead Q) [NeZero b.d] :
    gridReadout n w b = ∑ a : ZMod b.d, gridResidue n w a * b.test a := by
  simp only [gridResidue,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp [gridReadout,GridRead.val]

theorem recover_linear (hn : 40000 ≤ n) (f : ℕ → ℝ) :
    ∃ b : Fin (gridRank (powerAt n (1/2))) → GridRead (powerAt n (1/2)),
      ∀ w : ℕ → ℝ, (∑ i, gridReadout n w (b i)) = ∑ p ∈ central n, w p * f p := by
  obtain ⟨b,hb⟩ := fits_sqrt hn f
  refine ⟨b,fun w => ?_⟩
  unfold gridReadout
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [←mul_sum,hb p hp]

/-- Exact single-end residue sums on the true interval determine even the pair mass.
    Computing the reflected test still uses its arithmetic values. -/
theorem recover_joint (hn : 40000 ≤ n) :
    ∃ b : Fin (gridRank (powerAt n (1/2))) → GridRead (powerAt n (1/2)),
      (∀ w : ℕ → ℝ, (∑ i, gridReadout n w (b i)) =
        ∑ p ∈ central n, w p * ZwsAudit.theta (n-p)) ∧
      (∑ i, gridReadout n ZwsAudit.theta (b i)) / n = centralMass n := by
  obtain ⟨b,hb⟩ := recover_linear hn (fun p => ZwsAudit.theta (n-p))
  exact ⟨b,hb,by rw [hb,centralMass]⟩

theorem grid_injective (hn : 40000 ≤ n) {u v : ℕ → ℝ}
    (h : ∀ d : ℕ, 0 < d → d ≤ powerAt n (1/2) →
      ∀ a : ZMod d, gridResidue n u a = gridResidue n v a) :
    ∀ p ∈ central n, u p = v p := by
  intro p hp
  obtain ⟨b,hb⟩ := recover_linear hn (fun x => if x = p then 1 else 0)
  have he : (∑ i, gridReadout n u (b i)) = ∑ i, gridReadout n v (b i) := by
    refine sum_congr rfl fun i _ => ?_
    let _ : NeZero (b i).d := ⟨(b i).hd.ne'⟩
    rw [readout_eq,readout_eq]
    simp only [h (b i).d (b i).hd (b i).hq]
  rw [hb,hb] at he
  simpa [hp] using he

#print axioms readout_eq
#print axioms recover_linear
#print axioms recover_joint
#print axioms grid_injective

end ZwsAudit.PrimeMark
end
