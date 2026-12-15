import ZwsCheckFlipCell

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Flip
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ}

theorem flipped_identity (n a b u r Z : ℕ) (W : Finset ℕ) :
    weighted n a b u r (Cap.major n r Z W) =
      ∑ S ∈ allowed n r Z W, ∑ T ∈ allowed n r Z W, cross n a b u r W S T := by
  simp only [cross,weighted,Cap.major,pow_two,Finset.sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  refine sum_congr rfl fun T _ => ?_
  ring

theorem flipped_upper (h : Can n a b u r Z W K) :
    weighted n a b u r (Cap.major n r Z W) ≤
      expectedAt n a b u r W * height n r Z W + errors n Z W (lineE n r K) := by
  rw [flipped_identity]
  refine (sum_le_sum (fun S hs => sum_le_sum (fun T ht => cell_cap h hs ht))).trans ?_
  let I := allowed n r Z W
  have h1 : (∑ S ∈ I, ∑ T ∈ I, if S = T then expectedAt n a b u r W * weightAt S else 0) =
      expectedAt n a b u r W * height n r Z W := by
    change _ = expectedAt n a b u r W * ∑ S ∈ I, weightAt S
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    simp [hS]
  have h2 : I.card ≤ Z := basis_size _ _
  have h3 : 0 ≤ expense n W (lineE n r K) := by have := lineE_nn n r h.cost;unfold expense;positivity
  simp only [sum_add_distrib]
  rw [h1]
  refine add_le_add_right ?_ _
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc,← pow_two,errors]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr h2) 2) h3


def pairs (n a b u r : ℕ) :=
  (fiber n a b u r).filter fun s => s.Prime ∧ (n-r*s).Prime

def sumPr (n a b u r : ℕ) := ∑ s ∈ pairs n a b u r, Real.log s

theorem theta_nn (s : ℕ) : 0 ≤ theta s := by
  rw [theta]
  split
  · exact Real.log_natCast_nonneg _
  exact le_rfl

theorem flipped_lower (h : Can n a b u r Z W K) (hs : ∀ q ∈ W, q ≤ Z) (hz : Z ≤ a) :
    sumPr n a b u r * height n r Z W ^ 2 ≤ weighted n a b u r (Cap.major n r Z W) := by
  rw [sumPr,sum_mul,weighted]
  have he : pairs n a b u r ⊆ fiber n a b u r := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg he (fun s _ _ =>
    mul_nonneg (theta_nn s) (major_pos _ _ _ _ _)))
  apply le_of_eq
  refine sum_congr rfl fun s h' => ?_
  obtain ⟨ht,hp,hq⟩ := mem_filter.mp h'
  have ha := (mem_Ioc.mp ((in_zone h.hw h.pr).mp (mem_filter.mp ht).1).2.2).1
  have hg (p : ℕ) (hh : p.Prime) (hu : p ≤ Z) : ¬p ∣ n-r*s :=
    hh.coprime_iff_not_dvd.mp ((Nat.coprime_primes hh hq).mpr
      ((hu.trans hz).trans_lt ha).ne)
  have hb : survives W (n-r*s) := fun p he => hg p (h.hp p he) (hs p he)
  rw [exact_height hb (fun p hp he _ => hg p hp he),theta,ite_eq_left hp]

theorem switched (h : Can n a b u r Z W K) (hs : ∀ q ∈ W, q ≤ Z) (hz : Z ≤ a) :
    sumPr n a b u r ≤
      expectedAt n a b u r W / height n r Z W + errors n Z W (lineE n r K) := by
  have h1 : 1 ≤ height n r Z W := pool_pos _ h.size
  have h2 := one_le_pow₀ h1 (n:=2)
  have h3 : 0 ≤ errors n Z W (lineE n r K) := by
    have := lineE_nn n r h.cost
    unfold errors expense
    positivity
  have ht := (flipped_lower h hs hz).trans (flipped_upper h)
  have h4 : 0 < height n r Z W := zero_lt_one.trans_le h1
  rw [← mul_le_mul_iff_left₀ (pow_pos h4 2),add_mul]
  refine ht.trans (add_le_add ?_ (le_mul_of_one_le_right h3 h2))
  exact le_of_eq (by field_simp)

#print axioms flipped_upper
#print axioms switched

end ZwsAudit.Flip
end
