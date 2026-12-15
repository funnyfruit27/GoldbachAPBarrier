import ZwsCheckPrimeMarkBandFinal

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

def knock (T : ℝ) (V : Finset ℕ) (m : ℕ) :=
  ∏ q ∈ V, if q ∣ m then T else (1:ℝ)
def attenuate (n : ℕ) (T : ℝ) (V : Finset ℕ) :=
  ∏ q ∈ V, (1 - (1-T) * localMass n q)
def smoothCount (n : ℕ) (T : ℝ) (F P V : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ p ∈ sifted n F P, f p * knock T V (n-p)
def smoothDen (n : ℕ) (T : ℝ) (P V : Finset ℕ) :=
  Sieve.density (localMass n) P * attenuate n T V

lemma shifted_sieve (n q : ℕ) (F P : Finset ℕ) :
    sifted n F (insert q P) = (sifted n F P).filter (fun p => ¬ q ∣ n-p) := by
  ext p
  unfold sifted
  rw [mem_filter,mem_filter,mem_filter]
  simp only [survives,forall_mem_insert]
  tauto

lemma count_mix (hq : q ∉ V) (n : ℕ) (T : ℝ) (F P : Finset ℕ) (f : ℕ → ℝ) :
    smoothCount n T F P (insert q V) f =
      T*smoothCount n T F P V f + (1-T)*smoothCount n T F (insert q P) V f := by
  unfold smoothCount
  rw [shifted_sieve,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [knock,prod_insert hq]
  unfold knock
  by_cases hd : q ∣ n-p <;> simp only [hd,not_true_eq_false,not_false_eq_true,ite_true,ite_false] <;> ring

lemma den_mix {P : Finset ℕ} (hq : q ∉ V) (hp : q ∉ P) (n : ℕ) (T : ℝ) :
    smoothDen n T P (insert q V) =
      T*smoothDen n T P V + (1-T)*smoothDen n T (insert q P) V := by
  unfold smoothDen Sieve.density attenuate
  rw [prod_insert hq,prod_insert hp]
  ring

lemma smooth_base (n : ℕ) (T : ℝ) (F P : Finset ℕ) (f : ℕ → ℝ) :
    smoothCount n T F P ∅ f = sift n F P f ∧
    smoothDen n T P ∅ = Sieve.density (localMass n) P := by
  simp [smoothCount,smoothDen,sift,knock,attenuate]

lemma smooth_bound {F P : Finset ℕ} {f : ℕ → ℝ} (ht : 0 ≤ T) (hu : T ≤ 1) (hd : Disjoint P V)
    (h : ∀ Q : Finset ℕ, P ⊆ Q → Q ⊆ P ∪ V →
      |sift n F Q f - α*Sieve.density (localMass n) Q| ≤ β*Sieve.density (localMass n) Q+Z) :
    |smoothCount n T F P V f - α*smoothDen n T P V| ≤ β*smoothDen n T P V+Z := by
  induction V using Finset.induction_on generalizing P with
  | empty =>
    rw [(smooth_base n T F P f).1,(smooth_base n T F P f).2]
    exact h _ (Subset.refl P) subset_union_left
  | @insert q V hq ih =>
    have ht' := sub_nonneg.mpr hu
    have hp : q ∉ P := fun h => disjoint_left.mp hd h (mem_insert_self ..)
    have h1 : Disjoint P V := hd.mono_right (subset_insert ..)
    have h2 : Disjoint (insert q P) V := disjoint_insert_left.mpr ⟨hq,h1⟩
    have ha := ih h1 (fun Q hQ he => h Q hQ (he.trans (union_subset_union (Subset.refl P)
      (subset_insert ..))))
    have hb := ih h2 (fun Q hQ he => h Q ((subset_insert ..).trans hQ)
      (he.trans (by rw [insert_union,union_insert])))
    rw [count_mix hq,den_mix hq hp,abs_le]
    have h3 := mul_le_mul_of_nonneg_left (abs_le.mp ha).1 ht
    have h4 := mul_le_mul_of_nonneg_left (abs_le.mp hb).1 ht'
    have h5 := mul_le_mul_of_nonneg_left (abs_le.mp ha).2 ht
    have h6 := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 ht'
    exact ⟨by linarith only [h3,h4], by linarith only [h5,h6]⟩

#print axioms shifted_sieve
#print axioms count_mix
#print axioms den_mix
#print axioms smooth_base
#print axioms smooth_bound

end ZwsAudit.PrimeMark
end
