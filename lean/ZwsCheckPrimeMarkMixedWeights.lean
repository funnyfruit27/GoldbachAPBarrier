import ZwsCheckPrimeMarkMixedFull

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

variable {u v : ℕ → ℝ} {f : ℕ × ℕ → ℝ}

def boxProbe (n D E : ℕ) (f : ℕ × ℕ → ℝ) (p : ℕ) :=
  testAt (focusBox D E) f n p * signedValue n p

lemma probe_cost (hf : ∀ v ∈ focusBox D E, |f v| ≤ Z) (a b : ℕ) :
    |∑ p ∈ tunedSet n a b, boxProbe n D E f p| ≤ Z * divisorCost n a b D E := by
  simp only [boxProbe,testAt,sum_mul,divisorCost,Sweep.variation,mul_assoc]
  rw [sum_comm,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun v hv => ?_)
  rw [← mul_sum,abs_mul]
  exact mul_le_mul_of_nonneg_right (hf v hv) (abs_nonneg _)

lemma mixed_monotone (hd : d ≤ D) (he : e ≤ E) (n a b : ℕ) :
    divisorCost n a b d e ≤ divisorCost n a b D E :=
  sum_le_sum_of_subset_of_nonneg (focus_inc hd he) (fun _ _ _ => abs_nonneg _)

theorem probe_rate (g : Global) (ha : α < 1/4) (hb : β < 1/2)
    (A B : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D E, D ≤ powerAt n α → E ≤ powerAt n β →
    ∀ f, (∀ v ∈ focusBox D E, |f v| ≤ log n ^ B) →
      broadBound n (boxProbe n D E f) (ε * logUnit n A) := by
  filter_upwards [divisor_rectangle g ha hb (A+B) he,
    logNatTop.eventually (eventually_gt_atTop 0)] with n hh hl ev D E hd hv f hf a b hw
  refine (probe_cost hf a b).trans ((mul_le_mul_of_nonneg_left
    ((mixed_monotone hd hv n a b).trans (hh ev a b hw))
    (by positivity : 0 ≤ log n^B)).trans_eq ?_)
  rw [logUnit,logUnit,pow_add]
  field_simp

def dualWeight (u v : ℕ → ℝ) (i : ℕ × ℕ) := u i.1 * v i.2

lemma dual_product (hd : 1 ≤ D) (he : 1 ≤ E) (u v : ℕ → ℝ) (n p : ℕ) :
    stencil D u p * stencil E v (n-p) =
      u 1 * v 1 + testAt (focusBox D E) (dualWeight u v) n p := by
  have ht : (1,1) ∈ atomBox D E :=
    mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl,hd⟩,mem_Icc.mpr ⟨le_rfl,he⟩⟩
  have hh := add_sum_erase (atomBox D E) (fun i => dualWeight u v i * Sweep.flag n p i) ht
  rw [testAt,focusBox,show u 1*v 1 = dualWeight u v (1,1) * Sweep.flag n p (1,1) by
    simp [dualWeight,Sweep.flag,divides],hh,atomBox,sum_product]
  simp only [stencil,dualWeight,Sweep.flag,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def unitRule (D : ℕ) (u : ℕ → ℝ) := u 1 = 1 ∧ ∀ i ∈ Icc 1 D, |u i| ≤ 1

def doubly (n a b D E : ℕ) (u v : ℕ → ℝ) :=
  ∑ p ∈ tunedSet n a b, stencil D u p * stencil E v (n-p) * signedValue n p

theorem double_transfer (g : Global) (ha : α < 1/4) (hb : β < 1/2) (A : ℕ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D ∈ Icc 1 (powerAt n α), ∀ E ∈ Icc 1 (powerAt n β),
    ∀ u v, unitRule D u → unitRule E v → ∀ a b, Piece n a b →
      |errorAt n a b - doubly n a b D E u v| ≤ ε * logUnit n A := by
  filter_upwards [probe_rate g ha hb A 0 (half_pos hε),uniform_clean g A (half_pos hε),
    test_exists 1 A] with n ht hh hv ev D hd E he u v hu hw a b hs
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
  obtain ⟨he1,he2⟩ := mem_Icc.mp he
  have hp : ∀ z ∈ focusBox D E, |dualWeight u v z| ≤ log n ^ 0 := by
    intro z hz
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_erase.mp hz).2
    rw [dualWeight,abs_mul,pow_zero]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hw.2 _ hj)).trans (hu.2 _ hi)
  have hm := ht ev _ _ hd2 he2 _ hp a b hs
  have hr : |errorAt n a b - ∑ p ∈ tunedSet n a b, signedValue n p| ≤
      ε/2 * logUnit n A := hh ev _ _ hv.1 a b hs
  unfold boxProbe at hm
  simp only [doubly,dual_product hd1 he1,hu.1,hw.1,one_mul,add_mul,sum_add_distrib]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hm,abs_le.mp hr]

#print axioms probe_cost
#print axioms mixed_monotone
#print axioms probe_rate
#print axioms dual_product
#print axioms double_transfer

end ZwsAudit.PrimeMark
end
