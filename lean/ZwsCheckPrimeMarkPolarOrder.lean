import ZwsCheckPrimeMarkPolarEntry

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

variable {ι κ : Type} {s : Finset ι} {K G : ι → ι → ℝ}

def quadEval (s : Finset ι) (c : ι → ℝ) (K : ι → ι → ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, c i * c j * K i j

def posOn (s : Finset ι) (G : ι → ι → ℝ) := ∀ c : ι → ℝ, 0 ≤ quadEval s c G

def liftFloor (s : Finset ι) (K : ι → ι → ℝ) (b : ℝ) :=
  ∀ G : ι → ι → ℝ, posOn s G → ∀ c : ι → ℝ,
    b * quadEval s c G ≤ quadEval s c (fun i j => K i j * G i j)

lemma quad_eval_const (s : Finset ι) (c : ι → ℝ) (b : ℝ) :
    quadEval s c (fun _ _ => b) = b * (∑ i ∈ s, c i)^2 := by
  rw [quadEval,sq,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma quad_eval_congr {c : ι → ℝ} (h : ∀ i ∈ s, ∀ j ∈ s, K i j = G i j) :
    quadEval s c K = quadEval s c G := by
  unfold quadEval
  refine sum_congr rfl fun i hi => ?_
  exact sum_congr rfl fun j hj => by rw [h i hi j hj]

lemma quad_eval_add (s : Finset ι) (c : ι → ℝ) (K G : ι → ι → ℝ) :
    quadEval s c (fun i j => K i j + G i j) = quadEval s c K + quadEval s c G := by
  simp only [quadEval,mul_add,sum_add_distrib]

lemma quad_eval_scale (s : Finset ι) (c : ι → ℝ) (K : ι → ι → ℝ) (b : ℝ) :
    quadEval s c (fun i j => b * K i j) = b * quadEval s c K := by
  simp only [quadEval,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  exact sum_congr rfl fun _ _ => by ring

lemma quad_eval_sum (s : Finset ι) (c : ι → ℝ) (t : Finset κ) (K : κ → ι → ι → ℝ) :
    quadEval s c (fun i j => ∑ r ∈ t, K r i j) = ∑ r ∈ t, quadEval s c (K r) := by
  simp only [quadEval,mul_sum]
  rw [sum_comm (s:=t)]
  exact sum_congr rfl fun _ _ => sum_comm

lemma lift_gram {b : ℝ} (t : Finset κ) (w : κ → ℝ) (v : κ → ι → ℝ)
    (hw : ∀ q ∈ t, 0 ≤ w q) (hb : b ≤ Z)
    (hk : ∀ i ∈ s, ∀ j ∈ s, K i j = Z + ∑ q ∈ t, w q * v q i * v q j) :
    liftFloor s K b := by
  intro G hg c
  let u := fun q i => c i * v q i
  have hx : quadEval s c (fun i j => K i j * G i j) =
      Z * quadEval s c G + ∑ q ∈ t, w q * quadEval s (u q) G := by
    simp only [quadEval,mul_sum]
    conv_rhs => rhs;rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    conv_rhs => rhs;rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [hk i hi j hj,add_mul,mul_add,sum_mul,mul_sum,mul_left_comm (c i * c j) Z]
    congr 1
    exact sum_congr rfl fun q _ => by unfold u;ring
  rw [hx]
  exact (mul_le_mul_of_nonneg_right hb (hg c)).trans
    (le_add_of_nonneg_right (sum_nonneg fun q hq => mul_nonneg (hw q hq) (hg (u q))))

lemma floor_single (hk : liftFloor s K C) (c : ι → ℝ) :
    C * (∑ i ∈ s, c i)^2 ≤ quadEval s c K := by
  have h : posOn s (fun _ _ => 1) := by
    intro a
    rw [quad_eval_const,one_mul]
    exact sq_nonneg _
  simpa only [mul_one,quad_eval_const,one_mul] using hk _ h c

lemma floor_double (hk : liftFloor s K C) (hg : liftFloor s G C)
    (hc : 0 ≤ C) (c : ι → ℝ) :
    C^2 * (∑ i ∈ s, c i)^2 ≤ quadEval s c (fun i j => K i j * G i j) := by
  have h : posOn s G := fun a => (mul_nonneg hc (sq_nonneg _)).trans (floor_single hg a)
  rw [sq C,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (floor_single hg c) hc).trans (hk G h c)

#print axioms quad_eval_const
#print axioms quad_eval_congr
#print axioms quad_eval_add
#print axioms quad_eval_scale
#print axioms quad_eval_sum
#print axioms lift_gram
#print axioms floor_single
#print axioms floor_double

end ZwsAudit.PrimeMark
end
