import ZwsCheckZeroArithmetic

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def lower (n b u r : ℕ) := max u ((n-b-1)/r)
def upperIndex (n a r : ℕ) := (n-a-1)/r
def zone (n a b u r : ℕ) := Ioc (lower n b u r) (upperIndex n a r)
def width (n a b u r : ℕ) := ((zone n a b u r).card:ℝ)

theorem in_zone (hw : Window n a b) (hr : 1 ≤ r) :
    s ∈ zone n a b u r ↔ u < s ∧ r*s ≤ n ∧ n-r*s ∈ Ioc a b := by
  have h1 := hw.upper
  have h2 := hw.sorted
  have h3 := hw.large
  rw [zone,mem_Ioc,lower,upperIndex,max_lt_iff,Nat.div_lt_iff_lt_mul hr,
    Nat.le_div_iff_mul_le hr,Nat.mul_comm s r,mem_Ioc]
  omega

theorem zone_limit (h : s ∈ zone n a b u r) : u < s ∧ s ≤ n/r := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp h
  exact ⟨(le_max_left _ _).trans_lt h1,h2.trans
    (Nat.div_le_div_right ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))⟩

theorem width_le (n a b u r : ℕ) : width n a b u r ≤ (n:ℝ)/r := by
  have hw : (zone n a b u r).card ≤ n/r := by
    rw [zone,Nat.card_Ioc]
    exact (Nat.sub_le _ _).trans (Nat.div_le_div_right ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
  refine (Nat.cast_le.mpr hw).trans ?_
  by_cases hr : r = 0
  · simp [hr]
  exact (le_div_iff₀ (by positivity : (0:ℝ) < r)).mpr (by exact_mod_cast Nat.div_mul_le_self n r)

theorem root_interval (hw : Window n a b) (hb : b+u < n) :
    width n a b u 1 = expected a b := by
  have ha := hw.sorted
  rw [width,zone,Nat.card_Ioc,upperIndex,lower,Nat.div_one,Nat.div_one,
    show n-a-1-max u (n-b-1) = b-a by omega,Nat.cast_sub ha,expected]

theorem index_in (hw : Window n a b) (hu : 1 ≤ u) (hp : p ∈ Ioc a b)
    (hs : s ∈ (n-p).divisors) (hh : u < s) :
    (n-p)/s ∈ Icc 1 (n/u) ∧ s ∈ zone n a b u ((n-p)/s) := by
  have h1 := mem_Ioc.mp hp
  have h2 := hw.upper
  have h3 := hw.large
  have hd := Nat.dvd_of_mem_divisors hs
  have he := Nat.div_mul_cancel hd
  have h4 : 1 ≤ (n-p)/s := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
  constructor
  · exact mem_Icc.mpr ⟨h4,(Nat.le_div_iff_mul_le hu).mpr
      ((Nat.mul_le_mul_left _ hh.le).trans (he.le.trans (Nat.sub_le _ _)))⟩
  · rw [in_zone hw h4,he,Nat.sub_sub_self (by omega : p ≤ n)]
    exact ⟨hh,Nat.sub_le _ _,hp⟩

theorem index_out (hw : Window n a b) (hr : 1 ≤ r) (hs : s ∈ zone n a b u r) :
    n-r*s ∈ Ioc a b ∧ s ∈ (n-(n-r*s)).divisors ∧ u < s ∧ (n-(n-r*s))/s = r := by
  obtain ⟨h1,h2,h3⟩ := (in_zone hw hr).mp hs
  rw [Nat.sub_sub_self h2,Nat.mul_div_cancel _ (by omega : 0 < s)]
  exact ⟨h3, Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,Nat.ne_of_gt (Nat.mul_pos hr (by omega : 0 < s))⟩,h1,rfl⟩

#print axioms in_zone
#print axioms root_interval
#print axioms index_in
#print axioms index_out

end ZwsAudit.Zero
end
