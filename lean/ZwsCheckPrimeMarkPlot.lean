import ZwsCheckPrimeMarkSemi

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

def crop (n r z : ℕ) := survivors n r (start n / r) (stop n / r) z

lemma division_plot (hr : Nat.Prime r) (hb : 32*r^2 ≤ n) :
    r ≤ start n / r ∧ start n / r ≤ stop n / r ∧ r*(stop n / r) ≤ n ∧
      n ≤ 8*(Ioc (start n/r) (stop n/r)).card*r := by
  have ht := hr.two_le
  have hs : 32*r ≤ n := (Nat.mul_le_mul_left 32 (Nat.le_self_pow (by decide) r)).trans hb
  have h1 : 3*n-9 ≤ 8*start n ∧ 8*start n ≤ 3*n ∧ start n ≤ stop n ∧
      stop n ≤ n ∧ 5*n ≤ 8*stop n+7 := by unfold start stop;omega
  have hh : start n / r ≤ stop n / r := Nat.div_le_div_right h1.2.2.1
  refine ⟨(Nat.le_div_iff_mul_le hr.pos).mpr ?_,hh,
    (Nat.mul_div_le _ _).trans h1.2.2.2.1,?_⟩
  · rw [sq] at hb
    omega
  rw [Nat.card_Ioc,Nat.mul_assoc,Nat.sub_mul]
  have ha := Nat.div_mul_le_self (start n) r
  have ht' := Nat.lt_div_mul_add (a:=stop n) hr.pos
  omega

lemma crop_info (hr : Nat.Prime r) (hb : 32*r^2 ≤ n) (hp : p ∈ crop n r z) :
    p ∈ Ioc (start n) (stop n) ∧ beyond z (n-p) ∧
      ∃ s : ℕ, Nat.Prime s ∧ r < s ∧ p = r*s := by
  obtain ⟨hx,hy⟩ := mem_filter.mp hp
  have h0 : beyond z (n-p) := by
    intro q hq hd
    by_contra! h
    exact hy q ((mem_head (Nat.cast_nonneg _)).mpr ⟨by exact_mod_cast h,hq⟩) hd
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
  obtain ⟨hs,hpr⟩ := mem_filter.mp hs
  obtain ⟨ha,hb'⟩ := mem_Ioc.mp hs
  refine ⟨mem_Ioc.mpr ⟨?_,?_⟩,h0,s,hpr,(division_plot hr hb).1.trans_lt ha,rfl⟩
  · rw [mul_comm];exact (Nat.div_lt_iff_lt_mul hr.pos).mp ha
  · rw [mul_comm];exact (Nat.le_div_iff_mul_le hr.pos).mp hb'

lemma crop_unique (hr : Nat.Prime r) (ht : Nat.Prime t)
    (h1 : 32*r^2 ≤ n) (h2 : 32*t^2 ≤ n)
    (hp : p ∈ crop n r z) (hp' : p ∈ crop n t z) : r = t := by
  obtain ⟨s,hs,h,rfl⟩ := (crop_info hr h1 hp).2.2
  obtain ⟨u,hu,hh,eq⟩ := (crop_info ht h2 hp').2.2
  have ha := hr.dvd_mul.mp (show r ∣ t*u by rw [← eq]; exact dvd_mul_right ..)
  have hb := ht.dvd_mul.mp (show t ∣ r*s by rw [eq]; exact dvd_mul_right ..)
  rw [Nat.prime_dvd_prime_iff_eq hr ht,Nat.prime_dvd_prime_iff_eq hr hu] at ha
  rw [Nat.prime_dvd_prime_iff_eq ht hr,Nat.prime_dvd_prime_iff_eq ht hs] at hb
  omega

#print axioms division_plot
#print axioms crop_info
#print axioms crop_unique

end ZwsAudit.PrimeMark
end
