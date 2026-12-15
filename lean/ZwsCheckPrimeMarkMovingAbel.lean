import ZwsCheckPrimeMarkMovingWeights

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

variable {f u : ℕ → ℝ}

def broadBound (n : ℕ) (f : ℕ → ℝ) (C : ℝ) :=
  ∀ a b, Piece n a b → |∑ p ∈ tunedSet n a b, f p| ≤ C

def extendBy (n : ℕ) (f : ℕ → ℝ) (p : ℕ) :=
  if p ∈ tunedSet n (start n) (stop n) then f p else 0

lemma extend_range (hw : Piece n a b) (f : ℕ → ℝ) :
    ∑ p ∈ Ioc a b, extendBy n f p = ∑ p ∈ tunedSet n a b, f p := by
  unfold extendBy
  rw [← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [tunedSet,cleanCore,lowPeak,chosen,arena,mem_filter,mem_Ioc]
  have hl := hw.left
  have hr := hw.right
  exact ⟨fun h => ⟨⟨⟨⟨h.1,h.2.1.1.1.2⟩,h.2.1.1.2⟩,h.2.1.2⟩,h.2.2⟩, fun h =>
    ⟨h.1.1.1.1,⟨⟨⟨⟨hl.trans_lt h.1.1.1.1.1,h.1.1.1.1.2.trans hr⟩,
    h.1.1.1.2⟩,h.1.1.2⟩,h.1.2⟩,h.2⟩⟩

lemma broadBound.nonneg (hf : broadBound n f C) : 0 ≤ C :=
  (abs_nonneg _).trans (hf _ _ (Coupled.full n))

lemma broadBound.descend (hf : broadBound n f C) (hu : Antitone u)
    (h0 : ∀ p, 0 ≤ u p) (h1 : ∀ p, u p ≤ 1) :
    broadBound n (fun p => f p * u p) C := by
  intro a b hw
  have h : ∀ j : ℕ, a ≤ j → j ≤ b → |∑ p ∈ Ioc a j, extendBy n f p| ≤ C := by
    intro j hj hj'
    have hk : Piece n a j := ⟨hw.left,hj,hj'.trans hw.right⟩
    rw [extend_range hk]
    exact hf _ _ hk
  rw [← extend_range hw]
  have hq : extendBy n (fun p => f p * u p) = fun p => extendBy n f p * u p := by
    ext p
    unfold extendBy
    split <;> simp
  rw [hq]
  exact (Quint.abel hw.sorted hu h0 h).trans (mul_le_of_le_one_right hf.nonneg (h1 _))

lemma broadBound.ascend (hf : broadBound n f C) (hu : Monotone u)
    (h0 : ∀ p, 0 ≤ u p) (h1 : ∀ p, u p ≤ 1) :
    broadBound n (fun p => f p * u p) (2*C) := by
  have hm : Antitone (fun p => 1-u p) := fun _ _ hh => sub_le_sub_left (hu hh) 1
  have hh := hf.descend hm (fun p => sub_nonneg.mpr (h1 p))
    (fun p => sub_le_self 1 (h0 p))
  intro a b hw
  have hv := hh a b hw
  simp only [mul_sub,mul_one,sum_sub_distrib] at hv
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hv, abs_le.mp (hf a b hw)]

def invLog (p : ℕ) := (max 1 (log p))⁻¹

lemma invLog_down : Antitone invLog := by
  intro p q hp
  unfold invLog
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (lt_max_of_lt_left (by norm_num))
    (max_le_max le_rfl (log_order hp))

lemma invLog_nn (p : ℕ) : 0 ≤ invLog p := by unfold invLog; positivity
lemma invLog_le (p : ℕ) : invLog p ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)

lemma broadBound.invLeft (hf : broadBound n f C) :
    broadBound n (fun p => f p * invLog p) C :=
  hf.descend invLog_down invLog_nn invLog_le

lemma broadBound.invRight (hf : broadBound n f C) :
    broadBound n (fun p => f p * invLog (n-p)) (2*C) :=
  hf.ascend (fun _ _ h => invLog_down (Nat.sub_le_sub_left h _))
    (fun _ => invLog_nn _) (fun _ => invLog_le _)

#print axioms extend_range
#print axioms broadBound
#print axioms broadBound
#print axioms broadBound
#print axioms invLog_down
#print axioms invLog_nn
#print axioms invLog_le
#print axioms broadBound
#print axioms broadBound

end ZwsAudit.PrimeMark
end
