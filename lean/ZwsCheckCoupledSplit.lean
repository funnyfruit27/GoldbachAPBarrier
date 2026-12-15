import ZwsCheckCoupledPool

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Coupled
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def reserve (p m : ℕ) :=
  low p * low m + credit p * credit m

def cost (p m : ℕ) :=
  low p * credit m + credit p * low m

def tail (p m : ℕ) :=
  high p * (low m - credit m) + (low p - credit p) * high m + high p * high m

def addUp (n a b : ℕ) (F : ℕ → ℕ → ℝ) := ∑ p ∈ Ioc a b, F p (n-p)

lemma positive_parts (hp : 1 < p) (hm : 1 < m) :
    0 ≤ reserve p m ∧ 0 ≤ cost p m := by
  have h1 := low_nn hp
  have h2 := low_nn hm
  have h3 := credit_nn hp
  have h4 := credit_nn hm
  unfold reserve cost
  constructor <;> positivity

lemma exact_at (hp : 1 < p) (hm : 1 < m) :
    splitScore p * splitScore m = reserve p m + tail p m - cost p m := by
  rw [Quint.cut hp,Quint.cut hm,reserve,tail,cost]
  ring

lemma no_tail (hp : ¬undecided p) (hm : ¬undecided m) : tail p m = 0 := by
  simp [tail,high,hp,hm]

theorem decompose (hw : Frame n a b) :
    together n a b = addUp n a b reserve + addUp n a b tail - addUp n a b cost := by
  rw [together,addUp,addUp,addUp,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ hp => exact_at (hw.both hp).1 (hw.both hp).2

theorem nonnegative (hw : Frame n a b) :
    0 ≤ addUp n a b reserve ∧ 0 ≤ addUp n a b cost :=
  ⟨sum_nonneg fun _ hp => (positive_parts (hw.both hp).1 (hw.both hp).2).1,
    sum_nonneg fun _ hp => (positive_parts (hw.both hp).1 (hw.both hp).2).2⟩

#print axioms no_tail
#print axioms decompose
#print axioms nonnegative

end ZwsAudit.Coupled
end
