import ZwsCheckPrimeMarkReaderSum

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

def poll (n l h k : ℕ) (f : Reader) (p : ℕ) :=
  f (basket n l p h k).1 (basket n l p h k).2

def survey (n l j h k : ℕ) (f : Reader) :=
  ∑ p ∈ bin n l j, poll n l h k f p * modelValue n p

def voices (n l : ℕ) (h k : ℕ) (f : Reader) :=
  jointPrice (baseCut n l) (capAt l) (readFew h k f)

lemma poll_exact (hz : 1 ≤ baseCut n l) (hp : p ∈ bin n l j) (h k : ℕ) (f : Reader) :
    poll n l h k f p = f ∅ ∅ + testAt (book n l) (voices n l h k f) n p := by
  have hx : node n (primaryLevel l) p := node_at (full n) hp false
  have hy : node n (primaryLevel l) (n-p) := node_at (full n) hp true
  obtain ⟨hm,hs,ht⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hh := (mem_filter.mp (mem_filter.mp hm).1).2
  have he := price_inverse (n:=n) (readFew h k f) hs ht hh.2.2.1 hh.2.2.2
    hx.2.2.2.2 hy.2.2.2.2 hz (le_refl _)
  rw [show readFew h k f ∅ ∅ = f ∅ ∅ by simp [readFew]] at he
  exact he

lemma survey_exact (hz : 1 ≤ baseCut n l) (j h k : ℕ) (f : Reader) :
    survey n l j h k f - f ∅ ∅ * tally n (primaryLevel l) j (start n) (stop n) =
      testSum (book n l) (voices n l h k f) n (bin n l j) (modelValue n) := by
  change _ - _ * (∑ p ∈ bin n l j, modelValue n p) = _
  rw [survey,mul_sum,← sum_sub_distrib,testSum]
  refine sum_congr rfl fun p hp => ?_
  rw [poll_exact hz hp]
  ring

lemma price_variation {f : Reader} (hf : rated f) (hb : h+k ≤ l) (n j : ℕ) :
    |testSum (book n l) (voices n l h k f) n (bin n l j) (modelValue n)| ≤
      boost l * Sweep.variation (book n l) n (bin n l j) (modelValue n) := by
  simp only [testSum,testAt,sum_mul,Sweep.variation,mul_assoc]
  rw [sum_comm,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun v _ => ?_)
  rw [← mul_sum,abs_mul]
  exact mul_le_mul_of_nonneg_right (price_bound hf hb _ _) (abs_nonneg _)

lemma desk_price {f : Reader} (hf : rated f) (hb : h+k ≤ l) (hl : 32 ≤ l)
    (hz : 1 ≤ baseCut n l)
    (hd : distribution n (primaryLevel l) j (secondLevel l) (start n) (stop n) ε) :
    |survey n l j h k f - f ∅ ∅ * tally n (primaryLevel l) j (start n) (stop n)| ≤
      boost l * (ε * capacityAt n) := by
  rw [survey_exact hz]
  exact (price_variation hf hb n j).trans (mul_le_mul_of_nonneg_left
    (variation_bound hd (box_ok (gate_fits hl hz))) (boost_pos l).le)

#print axioms poll_exact
#print axioms survey_exact
#print axioms price_variation
#print axioms desk_price

end ZwsAudit.PrimeMark
end
