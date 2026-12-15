import ZwsCheckPrimeMarkTraceShadow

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

/-- A linear rule on individual arithmetic progressions; modulus and coefficient may
    depend on N. There is no upper bound on the modulus or on the family size. -/
structure APAtom where
  q : ℕ
  pos : 1 ≤ q
  y : ZMod q
  c : ℝ

def APAtom.val (b : APAtom) (p : ℕ) := if (p:ZMod b.q) = b.y then b.c else 0
def APAtom.mainTerm (n : ℕ) (b : APAtom) := b.c * stripMain n b.y

variable {ι : Type} {s₀ : Finset ι} {B₀ : ι → APAtom}

def CopiesRight (n : ℕ) (s : Finset ι) (B : ι → APAtom) :=
  ∀ p ∈ central n, (∑ i ∈ s, (B i).val p) = ZwsAudit.theta (n-p)

def APBill (s : Finset ι) (B : ι → APAtom) := ∑ i ∈ s, |(B i).c|
def APMain (n : ℕ) (s : Finset ι) (B : ι → APAtom) := ∑ i ∈ s, (B i).mainTerm n

lemma CopiesRight.total (h : CopiesRight n s₀ B₀) (w : ℕ → ℝ) :
    reflectedValue n w = ∑ i ∈ s₀, (B₀ i).c * gridResidue n w (B₀ i).y := by
  simp only [gridResidue,mul_sum]
  rw [sum_comm,reflectedValue]
  refine sum_congr rfl fun p hp => ?_
  rw [←h p hp,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [APAtom.val,mul_ite,mul_zero,mul_comm]

lemma CopiesRight.budget (h : CopiesRight n s₀ B₀) {w : ℕ → ℝ}
    (hw : TableAll n w C) :
    |reflectedValue n w - APMain n s₀ B₀| ≤ C*APBill s₀ B₀ := by
  rw [h.total,APMain,←sum_sub_distrib,APBill,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [APAtom.mainTerm,←mul_sub,abs_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hw _ (B₀ i).pos _) (abs_nonneg _)

theorem SignedFreedom.bill (h : SignedFreedom n C) (hf : CopiesRight n s₀ B₀) :
    |APMain n s₀ B₀| + (n:ℝ)*rootLog n ≤ C*APBill s₀ B₀ := by
  have hp : 0 ≤ (n:ℝ)*rootLog n := by unfold rootLog;positivity
  obtain ⟨u,hu,he⟩ := h _ (abs_of_nonneg hp).le
  obtain ⟨v,hv,hv'⟩ := h (-((n:ℝ)*rootLog n)) (by rw [abs_neg,abs_of_nonneg hp])
  have h1 := hf.budget hu
  have h2 := hf.budget hv
  rw [he,abs_le] at h1
  rw [hv',abs_le] at h2
  rw [←le_sub_iff_add_le,abs_le]
  constructor <;> linarith only [h1,h2]

theorem linear_barrier (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ {ι : Type} (s : Finset ι) (B : ι → APAtom),
      CopiesRight n s B →
      |APMain n s B| + (n:ℝ)*rootLog n ≤ ε * apErr n * APBill s B := by
  filter_upwards [trace_below_grh g he] with n hh ev ι s B hf
  exact (hh ev).bill hf

#print axioms CopiesRight.total
#print axioms CopiesRight.budget
#print axioms SignedFreedom.bill
#print axioms linear_barrier

end ZwsAudit.PrimeMark
end
