import ZwsCheckPrimeMarkRamForm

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

variable {ι : Type}

lemma common_phi (_hd : 0 < d) (ht : 0 < t) :
    (∑ q ∈ t.divisors, (q.totient:ℝ) * divides q d) = (t.gcd d:ℝ) := by
  have h1 : (t.divisors.filter fun q => q ∣ d) = (t.gcd d).divisors := by
    ext q
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,
      and_iff_left (Nat.gcd_pos_of_pos_left d ht).ne',and_iff_left ht.ne']
  simp only [divides,mul_ite,mul_one,mul_zero,← sum_filter,h1,← Nat.cast_sum,Nat.sum_totient]

lemma DivForm.first_expand (P : DivForm ι) (ht : 0 < t) :
    ∑ q ∈ t.divisors, (q.totient:ℝ) * P.modeAt q = P.first t := by
  simp only [DivForm.modeAt,mul_sum,DivForm.first]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← common_phi (P.pos i hi) ht,mul_sum]
  exact sum_congr rfl fun q _ => by ring

lemma DivForm.recover (P : DivForm ι) (hq : 0 < q) :
    Tune.raw q P.first = (q.totient:ℝ) * P.modeAt q :=
  (Tune.invert.mp (fun _ ht => P.first_expand ht)) q hq

def mainMode (q : ℕ) := mob q / q.totient

lemma mode_model (P : DivForm ι) (hq : 0 < q) :
    P.modeAt q - mainMode q * P.avg =
      (∑ t ∈ q.divisors.erase 1, mob (q/t) * P.first t) / q.totient := by
  have hm := P.recover hq
  have hh : 1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hq.ne'⟩
  rw [Tune.raw,← add_sum_erase _ _ hh,Nat.div_one,DivForm.first_one] at hm
  have hv : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [mainMode]
  field_simp
  linarith only [hm]

lemma binary_mode (n : ℕ) (hq : 0 < q) :
    singularTermBinary q n = Tune.ram n q * mainMode q * mainMode q := by
  rw [singularTermBinary,ite_eq_right hq.ne',Tune.ram,mainMode,mob]
  ring

#print axioms common_phi
#print axioms DivForm.first_expand
#print axioms DivForm.recover
#print axioms mode_model
#print axioms binary_mode

end ZwsAudit.PrimeMark
end
