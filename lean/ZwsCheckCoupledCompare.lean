import ZwsCheckCoupledSum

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

def flatDouble (n a b : ℕ) :=
  ∑ e ∈ band n, ∑ d ∈ band n, (mob e * mob d) *
      ∑ p ∈ Ioc a b, rate n e d * form d p * form e (n-p)

def fullDouble (n a b : ℕ) := ∑ p ∈ Ioc a b, pulse5 (n-p) * pulse5 p

lemma pointwise (hn : 1 < n) (hp : 0 < p) (hu : p < n) :
    pulse5 (n-p) * pulse5 p =
      ∑ e ∈ band n, ∑ d ∈ band n, (mob e * mob d) *
        (pairMask n e d p * form d p * form e (n-p)) := by
  rw [thin hn (by omega : 0 < n-p) (Nat.sub_le ..),thin hn hp hu.le,sum_mul]
  apply sum_congr rfl
  intro e _
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  by_cases h1 : e ∣ n-p <;> by_cases h2 : d ∣ p <;> simp [pairMask,h1,h2]
  ring

theorem comparison (hw : Frame n a b) :
    fullDouble n a b - flatDouble n a b = joint n a b := by
  have hn := hw.large
  have he : fullDouble n a b =
      ∑ e ∈ band n, ∑ d ∈ band n, (mob e * mob d) *
        ∑ p ∈ Ioc a b, pairMask n e d p * form d p * form e (n-p) := by
    rw [fullDouble]
    simp_rw [mul_sum]
    conv_rhs =>
      enter [2,e]
      rw [sum_comm]
    rw [sum_comm (s:=band n)]
    apply sum_congr rfl
    intro p hp
    have h := mem_Ioc.mp hp
    have hu := hw.upper
    exact pointwise (by omega) (by omega) (by omega)
  rw [he,flatDouble,joint,← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sub,← sum_sub_distrib,jointError]
  simp only [delta,sub_mul]

theorem uniform_crt (hw : Frame n a b) :
    |fullDouble n a b - flatDouble n a b| ≤ crtCost n := by
  have hn := hw.large
  rw [comparison hw]
  exact total_crt (by omega) hw.sorted hw.ab.2.2

#print axioms pointwise
#print axioms comparison
#print axioms uniform_crt

end ZwsAudit.Coupled
end
