import ZwsCheckPrimeMarkTwo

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

lemma bare (hd : d ∈ p.divisors) (ht : d ≤ Q)
    (hq : Q ≤ D^2) (hp : beyond D p) (hne : d ≠ 1) : d.Prime := by
  obtain ⟨r,hr,hv⟩ := Nat.exists_prime_and_dvd hne
  have hh := Nat.dvd_of_mem_divisors hd
  have hl := hp r hr (dvd_trans hv hh)
  obtain ⟨s,hs⟩ := hv
  by_cases h : s = 1
  · rwa [hs,h,mul_one]
  obtain ⟨t,ht1,ht2⟩ := Nat.exists_prime_and_dvd h
  have he := hp t ht1 (dvd_trans ht2 (dvd_trans
    (show s ∣ d by rw [hs];exact dvd_mul_left ..) hh))
  have hy : 0 < s := Nat.pos_of_dvd_of_pos (show s ∣ d by rw [hs];exact dvd_mul_left ..)
    (Nat.pos_of_mem_divisors hd)
  have hx := (Nat.mul_le_mul_left D (he.trans_le (Nat.le_of_dvd hy ht2)).le).trans_lt
    (Nat.mul_lt_mul_of_pos_right hl hy)
  rw [← hs,← sq] at hx
  exact (hx.not_ge (ht.trans hq)).elim

def located (D Q p : ℕ) := (later D Q).filter fun r => r ∣ p

lemma edge_set (hp : 0 < p) (hu : 1 ≤ Q) (hq : Q ≤ D^2) (hb : beyond D p) :
    eligible Q p = insert 1 (located D Q p) := by
  ext d
  simp only [eligible,located,mem_insert,mem_filter,in_later]
  constructor
  · rintro ⟨hd,ht⟩
    by_cases h : d = 1
    · exact Or.inl h
    have hv := bare hd ht hq hb h
    have hz := Nat.dvd_of_mem_divisors hd
    exact Or.inr ⟨⟨hv,hb _ hv hz,ht⟩,hz⟩
  rintro (rfl|⟨⟨_,_,h⟩,hd⟩)
  · exact ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hp.ne'⟩,hu⟩
  exact ⟨Nat.mem_divisors.mpr ⟨hd,hp.ne'⟩,h⟩

lemma rim_formula (hp : 0 < p) (hu : 1 ≤ Q) (hq : Q ≤ D^2) (hb : beyond D p) :
    plain Q p = log p - ∑ r ∈ located D Q p, (log p - log r) := by
  have h1 : 1 ∉ located D Q p :=
    fun h => (in_later.mp (mem_filter.mp h).1).1.ne_one rfl
  have he := edge_set hp hu hq hb
  unfold eligible at he
  simp only [plain,mul_ite,mul_zero,← sum_filter,he,sum_insert h1,
    show mob 1 = 1 by simp [mob],Nat.cast_one,log_one,sub_zero,one_mul]
  rw [sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun r hr => by
    rw [Zero.mobp (in_later.mp (mem_filter.mp hr).1).1,neg_one_mul]

#print axioms bare
#print axioms edge_set
#print axioms rim_formula

end ZwsAudit.PrimeMark
end
