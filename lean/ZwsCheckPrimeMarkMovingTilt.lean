import ZwsCheckPrimeMarkMovingAtoms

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

variable {F : Finset (ℕ × ℕ)}

def normAtom (l : Bool) (p : ℕ) := if l then invLog p else 1

def markedPart (l r : Bool) (F : Finset (ℕ × ℕ)) (n p : ℕ) :=
  atomicSum l r F n p * signedValue n p * normAtom l p * normAtom r (n-p)

lemma normBound {f : ℕ → ℝ} (hf : broadBound n f C) (l r : Bool) :
    broadBound n (fun p => f p * normAtom l p * normAtom r (n-p)) (2*C) := by
  have hb : broadBound n (fun p => f p * normAtom l p) C := by
    cases l
    · simpa only [normAtom,Bool.false_eq_true,ite_false,mul_one] using hf
    · exact hf.invLeft
  cases r
  · simp only [normAtom,Bool.false_eq_true,ite_false,mul_one]
    intro a b hw
    exact (hb a b hw).trans (by linarith only [hf.nonneg])
  · exact hb.invRight

lemma tunedInfo (hn : 4096 ≤ n) (hw : Piece n a b) (hp : p ∈ tunedSet n a b) :
    0 < p ∧ p < n ∧ 1 ≤ log p ∧ 1 ≤ log (n-p:ℕ) ∧ Squarefree p ∧ Squarefree (n-p) := by
  obtain ⟨h1,hs⟩ := mem_filter.mp hp
  have hi := mem_Ioc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h1).1).1).1
  have hl := hw.left
  have hr := hw.right
  unfold Coupled.start at hl
  unfold Coupled.stop at hr
  have ht : (1:ℝ) ≤ log (4:ℕ) := by
    rw [Nat.cast_ofNat]
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr
      (Real.exp_one_lt_d9.le.trans (by norm_num))
  exact ⟨by omega,by omega,ht.trans (log_order (show 4 ≤ p by omega)),
    ht.trans (log_order (show 4 ≤ n-p by omega)),hs⟩

theorem atom_total_rate (g : Global) (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ (l r : Bool) F, F ⊆ powerFamily n α →
    broadBound n (markedPart l r F n) (ε * logUnit n A) := by
  filter_upwards [swing_rate g ha A 2 (half_pos he),eventually_ge_atTop 4096,
    logNatTop.eventually (eventually_ge_atTop 1)] with n hh hn hl ev l r F hF a b hw
  have hu : broadBound n (swingWeight n · α (atomWeight l r F)) (ε/2 * logUnit n A) :=
    hh ev _ (atomic_adjust hl (by omega) ha l r F)
  have hm := normBound hu l r a b hw
  rw [show 2*(ε/2 * logUnit n A) = ε*logUnit n A by ring] at hm
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) hm
  intro p hp
  obtain ⟨hl,hr,_⟩ := tunedInfo hn hw hp
  simp only [swingWeight,markedPart,atomic_at hl hr hF]

#print axioms normBound
#print axioms tunedInfo
#print axioms atom_total_rate

end ZwsAudit.PrimeMark
end
