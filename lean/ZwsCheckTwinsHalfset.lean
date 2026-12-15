import ZwsCheckTwinsDiscount

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def hits (W : Finset ℕ) (p : ℕ) := W.filter (fun q => q ∣ p)

lemma hit_primes (hw : ∀ q ∈ W, Nat.Prime q) (p : ℕ) : ∀ q ∈ hits W p, Nat.Prime q :=
  fun q hq => hw q (mem_filter.mp hq).1

lemma halfset (W : Finset ℕ) :
    ∃ V ⊆ W, modulus V ^ 2 ≤ modulus W ∧ W.card ≤ 2 * V.card + 1 := by
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (Nat.div_le_self W.card 2)
  have h1 : modulus (W \ S) * modulus S = modulus W := prod_sdiff hs
  rcases le_total (modulus S) (modulus (W \ S)) with h | h
  · refine ⟨S,hs,?_,by omega⟩
    rw [sq,← h1]
    exact Nat.mul_le_mul_right _ h
  refine ⟨W \ S,sdiff_subset,?_,?_⟩
  · rw [sq,← h1]
    exact Nat.mul_le_mul_left _ h
  rw [card_sdiff_of_subset hs]
  omega

def lightsets (n : ℕ) (W : Finset ℕ) :=
  W.powerset.filter fun V => modulus V ^ 2 ≤ n

def eulerCost (W : Finset ℕ) (B : ℝ) := ∏ q ∈ W, (1+B^2/q)

lemma one_sample (hw : ∀ q ∈ W, Nat.Prime q) (hp : 0 < p) (hu : p ≤ n) {B : ℝ} (hb : 1 ≤ B) :
    B^(hits W p).card ≤
    B * ∑ V ∈ lightsets n W, if modulus V ∣ p then (B^2)^V.card else 0 := by
  obtain ⟨V,hv,hm,hc⟩ := halfset (hits W p)
  have hd : modulus (hits W p) ∣ p :=
    (mod_dvd (hit_primes hw p)).mpr fun _ h => (mem_filter.mp h).2
  have h1 : V ∈ lightsets n W := mem_filter.mpr ⟨mem_powerset.mpr
    (hv.trans (filter_subset _ _)),hm.trans ((Nat.le_of_dvd hp hd).trans hu)⟩
  have h2 : modulus V ∣ p := dvd_trans (prod_dvd_prod_of_subset _ _ _ hv) hd
  refine (pow_le_pow_right₀ hb hc).trans ?_
  rw [pow_succ,pow_mul,mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hb)
  refine le_trans ?_ (single_le_sum (f:=fun T : Finset ℕ =>
    if modulus T ∣ p then (B^2)^T.card else 0) (fun _ _ => by split <;> positivity) h1)
  rw [ite_eq_left h2]

#print axioms halfset
#print axioms one_sample

end ZwsAudit.Twins
end
