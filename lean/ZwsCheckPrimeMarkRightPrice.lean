import ZwsCheckPrimeMarkRightGate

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

def rightLabel (n l k p : ℕ) := menu (rightCut n l) k (n-p)
def ranked (f : Finset ℕ → ℝ) := f ∅ = 0 ∧ ∀ S, |f S| ≤ 1
def perTag (Y K k : ℕ) (f : Finset ℕ → ℝ) (e : ℕ) :=
  if lives Y K e then diffAt (fun V => f (fewest k V)) e.primeFactors else 0
def mixCoeff (n Y K k : ℕ) (f : Finset ℕ → ℝ) (v : ℕ × ℕ) :=
  chip n v.1 * perTag Y K k f v.2

lemma tag_bound {f : Finset ℕ → ℝ} (hf : ranked f) (hk : k ≤ l) (Y e : ℕ) :
    |perTag Y (capAt l) k f e| ≤ boost l := by
  have ha := price_bound (f:=fun _ V => f V) (fun _ => hf.2) (h:=0) (by simpa using hk : 0+k ≤ l)
    Y (1,e)
  have ht : freeOfLarge Y 1 := fun _ hp hd => (hp.not_dvd_one hd).elim
  have hu : lives Y (capAt l) 1 := ⟨ht,by simp [num]⟩
  simpa only [jointPrice,hu,true_and,jointDiff,readFew,Nat.primeFactors_one,diffAt_empty,
    perTag] using! ha

lemma perTag_read (hf : Squarefree m) (hb : beyond z m) (hc : num m ≤ K)
    (hy : 1 ≤ Y) (hd : Y^K ≤ D) (f : Finset ℕ → ℝ) (k : ℕ) :
    f (menu Y k m) = ∑ e ∈ words z D, perTag Y K k f e * divides e m := by
  have ht := valid_power hf hb hc hy hd (diffAt (fun V => f (fewest k V)))
  rw [diffAt_invert] at ht
  refine ht.symm.trans ?_
  rw [validWords,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases h1 : e ∣ m <;> by_cases h2 : lives Y K e <;> simp [perTag,divides,h1,h2]

lemma mix_expand {f : Finset ℕ → ℝ} (hf : ranked f) (hp : p ∈ kept n i j a b)
    (hD : 1 ≤ D) (hK : num (n-p) ≤ K) (hY : 1 ≤ Y) (hE : Y^K ≤ E) (k : ℕ) :
    probe n D p * f (menu Y k (n-p)) =
      testAt (Sweep.box (cut n i) D E) (mixCoeff n Y K k f) n p := by
  obtain ⟨hm,hs,ht⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hx := (mem_filter.mp (mem_filter.mp hm).1).2
  have hv : (1,1) ∈ words (cut n i) D ×ˢ words (cut n i) E :=
    mem_product.mpr ⟨words_one _ hD,words_one _ ((one_le_pow₀ hY).trans hE)⟩
  let w := fun v => mixCoeff n Y K k f v * Sweep.flag n p v
  have h1 : w (1,1) = 0 := by simp [w,mixCoeff,perTag,hf.1]
  have he := add_sum_erase _ w hv
  rw [h1,zero_add] at he
  refine Eq.trans ?_ he.symm
  rw [probe_eq hs hx.2.2.1,perTag_read ht hx.2.2.2 hK hY hE f k,Finset.sum_product,sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun e _ => by unfold w Sweep.flag mixCoeff;dsimp;ring

#print axioms tag_bound
#print axioms perTag_read
#print axioms mix_expand

end ZwsAudit.PrimeMark
end
