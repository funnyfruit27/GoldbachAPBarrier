import ZwsCheckPrimeMarkLatticeMain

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

structure DivForm (ι : Type) where
  pool : Finset ι
  freq : ι → ℕ
  amp : ι → ℝ
  pos : ∀ i ∈ pool, 1 ≤ freq i

variable {ι κ : Type}

def DivForm.within (P : DivForm ι) (n : ℕ) := ∀ i ∈ P.pool, P.freq i ≤ n
def DivForm.evalAt (P : DivForm ι) (r : ℕ) :=
  ∑ i ∈ P.pool, P.amp i * divides (P.freq i) r
def DivForm.avg (P : DivForm ι) := ∑ i ∈ P.pool, P.amp i / P.freq i
def DivForm.modeAt (P : DivForm ι) (q : ℕ) :=
  ∑ i ∈ P.pool, (P.amp i / P.freq i) * divides q (P.freq i)
def DivForm.first (P : DivForm ι) (r : ℕ) :=
  ∑ i ∈ P.pool, P.amp i / P.freq i * (r.gcd (P.freq i))
def DivForm.dual (P : DivForm ι) (R : DivForm κ) (n : ℕ) :=
  ∑ i ∈ P.pool, ∑ j ∈ R.pool,
    Coupled.rate n (R.freq j) (P.freq i) * (P.amp i * R.amp j)
def DivForm.biprod (P : DivForm ι) (R : DivForm κ) (N n : ℕ) :=
  ∑ q ∈ Icc 1 N, Tune.ram n q * P.modeAt q * R.modeAt q

lemma DivForm.first_one (P : DivForm ι) : P.first 1 = P.avg := by
  simp [DivForm.first,DivForm.avg]

lemma DivForm.mode_one (P : DivForm ι) : P.modeAt 1 = P.avg := by
  simp [DivForm.modeAt,DivForm.avg,divides]

lemma gcd_factors (hd : 1 ≤ d) (hm : d ≤ D) (he : 1 ≤ e) (f : ℕ → ℝ) :
    (∑ q ∈ Icc 1 D, f q * divides q d * divides q e) =
      ∑ q ∈ (e.gcd d).divisors, f q := by
  have ht : (e.gcd d).divisors ⊆ Icc 1 D := Zero.div_range
    (mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_right _ hd,
      (Nat.le_of_dvd hd (Nat.gcd_dvd_right e d)).trans hm⟩)
  calc
    _ = ∑ q ∈ Icc 1 D, if q ∈ (e.gcd d).divisors then f q else 0 := by
      refine sum_congr rfl fun q _ => ?_
      have hh := (Nat.gcd_pos_of_pos_left d he).ne'
      by_cases h1 : q ∣ d <;> by_cases h2 : q ∣ e <;>
        simp [divides,Nat.mem_divisors,hh,Nat.dvd_gcd_iff,h1,h2]
    _ = _ := by rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ht]

lemma ram_diagonal (hd : 1 ≤ d) (hm : d ≤ D) (he : 1 ≤ e) (n : ℕ) (c a : ℝ) :
    Coupled.rate n e d * (c*a) =
      ∑ q ∈ Icc 1 D, Tune.ram n q * (c / d * divides q d) * (a / e * divides q e) := by
  calc
    _ = ((e:ℝ)*d*Coupled.rate n e d) * (c/d * (a/e)) := by field_simp
    _ = _ := by
      rw [Tune.diagonal_rate he hd,← Tune.ram_sum n _ (Nat.gcd_pos_of_pos_left _ he),
        ← gcd_factors hd hm he,sum_mul]
      exact sum_congr rfl fun _ _ => by ring

lemma DivForm.diagonal {P : DivForm ι} (hp : P.within D) (R : DivForm κ) (n : ℕ) :
    P.dual R n = P.biprod R D n := by
  unfold DivForm.dual DivForm.biprod DivForm.modeAt
  have expand (q : ℕ) : Tune.ram n q *
        (∑ i ∈ P.pool, P.amp i / P.freq i * divides q (P.freq i)) *
        (∑ j ∈ R.pool, R.amp j / R.freq j * divides q (R.freq j)) =
      ∑ i ∈ P.pool, ∑ j ∈ R.pool,
        Tune.ram n q * (P.amp i / P.freq i * divides q (P.freq i)) *
          (R.amp j / R.freq j * divides q (R.freq j)) := by
    conv_lhs => lhs; rw [mul_sum]
    rw [sum_mul]
    simp only [mul_sum]
  simp_rw [expand]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  exact ram_diagonal (P.pos i hi) (hp i hi) (R.pos j hj) n _ _

#print axioms DivForm.first_one
#print axioms DivForm.mode_one
#print axioms gcd_factors
#print axioms ram_diagonal
#print axioms DivForm.diagonal

end ZwsAudit.PrimeMark
end
