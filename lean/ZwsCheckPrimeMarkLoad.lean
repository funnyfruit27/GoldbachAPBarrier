import ZwsCheckAbelMain

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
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
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def loadSet (U : Finset ℕ) (X : ℕ) :=
  (Icc 1 X).filter fun q => Squarefree q ∧ ∀ p ∈ U, ¬ p ∣ q
def loadWeight (U : Finset ℕ) (X : ℕ) := ∑ q ∈ loadSet U X, Zero.coeff q

lemma level_zero (X : ℕ) : loadWeight ∅ X = levelSum X := by
  refine sum_subset (filter_subset ..) ?_
  intro q hq he
  have hh : ¬ Squarefree q := fun hf => he (mem_filter.mpr ⟨hq,hf,by simp⟩)
  simp [Zero.coeff,mob,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hh]

lemma load_insert (hr : r.Prime) (U : Finset ℕ) (X : ℕ) :
    loadWeight U X ≤ (1 + Zero.coeff r) * loadWeight (insert r U) X := by
  have he : (loadSet U X).filter (fun q => ¬ r ∣ q) = loadSet (insert r U) X := by
    ext x
    simp only [loadSet,mem_filter,forall_mem_insert]
    tauto
  rw [add_mul,one_mul,loadWeight,← sum_filter_add_sum_filter_not (loadSet U X)
    (fun q => r ∣ q),he,add_comm]
  refine add_le_add le_rfl ?_
  unfold loadWeight
  rw [mul_sum]
  let V := (loadSet U X).filter (fun q => r ∣ q)
  have seen (q : ℕ) (hq : q ∈ V) :
      q/r ∈ loadSet (insert r U) X ∧ q = r * (q/r) ∧ r.Coprime (q/r) := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hq
    obtain ⟨hc,hd,hf⟩ := mem_filter.mp ha
    obtain ⟨h1,h2⟩ := mem_Icc.mp hc
    have hh := Nat.mul_div_cancel' hb
    have hv := Nat.div_dvd_of_dvd hb
    have hu : r.Coprime (q/r) := Nat.coprime_of_squarefree_mul (by rwa [hh])
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hv h1,
      (Nat.le_of_dvd h1 hv).trans h2⟩,hd.squarefree_of_dvd hv,?_⟩,hh.symm,hu⟩
    intro p hp
    rcases mem_insert.mp hp with e|e
    · subst p
      exact hr.coprime_iff_not_dvd.mp hu
    exact fun h => hf p e (dvd_trans h hv)
  refine sum_le_sum_of_injOn (fun q => q/r) ?_ (image_subset_iff.mpr (fun q hq => (seen q hq).1))
    ?_ (fun q _ _ => mul_nonneg (Zero.coeff_nonneg _) (Zero.coeff_nonneg _))
  · intro q hq p hp hx
    exact (seen q hq).2.1.trans ((congrArg (r * ·) hx).trans (seen p hp).2.1.symm)
  · intro q hq
    rw [← Zero.coeff_mul (seen q hq).2.2,← (seen q hq).2.1]

lemma level_load (hU : ∀ r ∈ U, Nat.Prime r) (X : ℕ) :
    levelSum X ≤ (∏ r ∈ U, (1 + Zero.coeff r)) * loadWeight U X := by
  induction U using Finset.induction_on with
  | empty => simp [level_zero]
  | @insert r U hr ih =>
    have hh := ih (fun p hp => hU p (mem_insert_of_mem hp))
    rw [prod_insert hr,mul_comm (1 + _),mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (load_insert (hU _ (mem_insert_self ..)) U X)
      (prod_nonneg fun p _ => add_nonneg zero_le_one (Zero.coeff_nonneg _)))

#print axioms level_zero
#print axioms load_insert
#print axioms level_load

end ZwsAudit.PrimeMark
end
