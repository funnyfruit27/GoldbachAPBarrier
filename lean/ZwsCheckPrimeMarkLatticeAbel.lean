import ZwsCheckPrimeMarkLatticeForm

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

variable {f : ℕ → ℝ} {u : ℕ → ℕ}

def shortInv (b : ℕ) (u : ℕ → ℕ) : Prop :=
  ∀ {a : ℕ} {D : ℝ} {f : ℕ → ℝ}, 0 ≤ D → stable a b f D →
    stable a b (fun p => f p * invLog (u p)) (2*D)

lemma inv_ascending (b : ℕ) : shortInv b id := by
  intro a D f hd h j ha hj
  refine (Quint.abel (f:=f) (C:=D) ha invLog_down invLog_nn
    (fun i h1 h2 => h i h1 (h2.trans hj))).trans ?_
  exact (mul_le_of_le_one_right hd (invLog_le _)).trans (by linarith)

lemma inv_descending (n b : ℕ) : shortInv b (fun p => n-p) := by
  intro a D f hd h j ha hj
  have hm : Antitone (fun p => 1-invLog (n-p)) :=
    fun _ _ hh => sub_le_sub_left (invLog_down (Nat.sub_le_sub_left hh n)) _
  have ht := Quint.abel (f:=f) (C:=D) ha hm (fun _ => sub_nonneg.mpr (invLog_le _))
    (fun i h1 h2 => h i h1 (h2.trans hj))
  have hv := ht.trans (mul_le_of_le_one_right hd (sub_le_self _ (invLog_nn _)))
  simp only [mul_sub,mul_one,sum_sub_distrib] at hv
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (h j ha hj),abs_le.mp hv]

lemma local_stable (hu : shortInv b u) (hc : 0 ≤ C) (hf : stable a b f C)
    (h : logPrices n) (hd : d ∈ Icc 1 n) :
    stable a b (fun p => f p * localWeight n d (u p)) (C * (3 * log n ^ 4)) := by
  intro j ha hj
  have ht := mul_le_mul (hf j ha hj) (h d hd).1 (abs_nonneg _) hc
  have hv := mul_le_mul (hu hc hf j ha hj) (h d hd).2 (abs_nonneg _) (by positivity)
  rw [← abs_mul] at ht hv
  have he : (∑ p ∈ Ioc a j, f p * localWeight n d (u p)) =
      (∑ p ∈ Ioc a j, f p) * edgeA (standard n) d +
      (∑ p ∈ Ioc a j, f p * invLog (u p)) * edgeB (standard n) d := by
    rw [sum_mul,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by rw [localWeight]; ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  linarith only [ht,hv]

lemma lattice_stable {z : Triplet} (hx : partialLog n b u) (hu : shortInv b u)
    (hc : 0 ≤ C) (hf : stable a b f C) (h : logPrices n)
    (hn : 4096 ≤ n) (hd : D ≤ 8*standard n) (hz : z ∈ latticeBox n D) :
    stable a b (fun p => f p * latticeWeight n z (u p)) (C * (18 * log n ^ 9)) := by
  have hl := log_nn n
  have he := (standard_upper hn).1
  obtain ⟨h1,h2,h3,h4⟩ := lattice_info hz
  have h5 : z.1 ∈ Icc 1 n := mem_Icc.mpr ⟨by omega,h2.trans he⟩
  have h6 := Icc_subset_Icc_right (hd.trans he) h3
  have h7 : |gateRule n z.2.2| ≤ 1 := (binomial_ok _ _ (gateCut n)).2 _ h4
  have ha := local_stable hu (by positivity) (hx hc hf) h h5
  have hb := local_stable hu (by positivity) ha h h6
  intro j hj ht
  have hr := hb j hj ht
  simp only [latticeWeight,← mul_assoc]
  rw [← sum_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) h7).trans (hr.trans_eq (by ring))

#print axioms inv_ascending
#print axioms inv_descending
#print axioms local_stable
#print axioms lattice_stable

end ZwsAudit.PrimeMark
end
