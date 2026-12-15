import ZwsCheckPrimeMarkTariff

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

def menu (Y h p : ℕ) := fewest h (marked Y p)
def basket (n l p h k : ℕ) := (menu (baseCut n l) h p, menu (baseCut n l) k (n-p))
def book (n l : ℕ) := Sweep.box (cut n (primaryLevel l)) (labelCap n l) (labelCap n l)

lemma joint_one (f : Reader) (Y K : ℕ) : jointPrice Y K f (1,1) = f ∅ ∅ := by
  have ht : freeOfLarge Y 1 := fun _ hp hd => (hp.not_dvd_one hd).elim
  simp [jointPrice,lives,ht,num,joint_base]

lemma price_doubles (f : Reader) (Y K z D n p : ℕ) :
    (∑ v ∈ words z D ×ˢ words z D, jointPrice Y K f v * Sweep.flag n p v) =
      ∑ d ∈ validWords z D Y K p, ∑ e ∈ validWords z D Y K (n-p),
        jointDiff f d.primeFactors e.primeFactors := by
  rw [sum_product,validWords,validWords,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_filter]
  by_cases hh : d ∣ p ∧ lives Y K d
  · rw [ite_eq_left hh]
    refine sum_congr rfl fun e _ => ?_
    simp only [jointPrice,Sweep.flag,divides,hh.1,hh.2,true_and,ite_true,one_mul]
    by_cases he : e ∣ n-p <;> by_cases he' : lives Y K e <;> simp [he,he']
  rw [ite_eq_right hh]
  refine sum_eq_zero fun e _ => ?_
  by_cases hd : d ∣ p
  · have hq : ¬ lives Y K d := fun hl => hh ⟨hd,hl⟩
    simp [jointPrice,hq]
  simp [Sweep.flag,divides,hd]

lemma price_inverse (f : Reader)
    (hp : Squarefree p) (hm : Squarefree (n-p)) (hx : beyond z p) (hy : beyond z (n-p))
    (hu : num p ≤ K) (hv : num (n-p) ≤ K) (hY : 1 ≤ Y) (hD : Y^K ≤ D) :
    f (marked Y p) (marked Y (n-p)) =
      f ∅ ∅ + testAt (Sweep.box z D D) (jointPrice Y K f) n p := by
  have hd := (one_le_pow₀ hY (n:=K)).trans hD
  have ht : (1,1) ∈ words z D ×ˢ words z D :=
    mem_product.mpr ⟨words_one _ hd,words_one _ hd⟩
  let c := fun v => jointPrice Y K f v * Sweep.flag n p v
  have he := add_sum_erase (words z D ×ˢ words z D) c ht
  have h1 : c (1,1) = f ∅ ∅ := by simp [c,joint_one,Sweep.flag,divides]
  rw [h1] at he
  refine Eq.trans ?_ he.symm
  unfold c
  rw [price_doubles,← joint_inverse f,← valid_power hp hx hu hY hD
    (fun U => ∑ V ∈ (marked Y (n-p)).powerset, jointDiff f U V)]
  refine sum_congr rfl fun d _ => ?_
  exact (valid_power hm hy hv hY hD (jointDiff f d.primeFactors)).symm

#print axioms joint_one
#print axioms price_doubles
#print axioms price_inverse

end ZwsAudit.PrimeMark
end
