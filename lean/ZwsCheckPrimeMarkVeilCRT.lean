import ZwsCheckPrimeMarkVeilCenter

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

lemma raw_pair [NeZero d] [NeZero e] (h : Nat.Coprime d e) (f : ZMod d → ℝ) (g : ZMod e → ℝ) :
    (∑ x : ZMod (d*e), f (ZMod.castHom (dvd_mul_right d e) (ZMod d) x) *
      g (ZMod.castHom (dvd_mul_left e d) (ZMod e) x)) / (↑(d*e:ℕ):ℝ) =
      ((∑ x : ZMod d, f x)/(d:ℝ))*((∑ x : ZMod e, g x)/(e:ℝ)) := by
  have hx := (ZMod.chineseRemainder h).toEquiv.sum_comp (fun x => f x.1 * g x.2)
  rw [Fintype.sum_prod_type] at hx
  simp only [← mul_sum,← sum_mul] at hx
  rw [div_mul_div_comm,Nat.cast_mul]
  refine congrArg (· / ((d:ℝ)*e)) (Eq.trans ?_ hx)
  refine sum_congr rfl fun x _ => ?_
  change _ = f ((ZMod.chineseRemainder h) x).1 * g ((ZMod.chineseRemainder h) x).2
  rw [← ZMod.natCast_zmod_val x]
  simp only [map_natCast]
  rfl

lemma raw_split [NeZero M] [NeZero d] [NeZero e] (hd : d ∣ M) (he : e ∣ M)
    (h : Nat.Coprime d e) (f : ZMod d → ℝ) (g : ZMod e → ℝ) :
    (∑ x : ZMod M, f (ZMod.castHom hd (ZMod d) x) *
      g (ZMod.castHom he (ZMod e) x))/(M:ℝ) =
      ((∑ x : ZMod d, f x)/(d:ℝ))*((∑ x : ZMod e, g x)/(e:ℝ)) := by
  have hh := avg_residue (h.mul_dvd_of_dvd_of_dvd hd he) (fun x =>
    f (ZMod.castHom (dvd_mul_right d e) (ZMod d) x) *
    g (ZMod.castHom (dvd_mul_left e d) (ZMod e) x))
  simp only [cast_reduce] at hh
  exact hh.trans (raw_pair h f g)

def rawClean (U : Finset ℕ) [NeZero M] (x : ZMod M) := Sieve.density (Sieve.flag x.val) U

lemma raw_flag [NeZero M] [NeZero d] (hd : d ∣ M) (x : ZMod M) :
    Sieve.flag x.val d = if ZMod.castHom hd (ZMod d) x = 0 then 1 else 0 := by
  have hv : d ∣ x.val ↔ ZMod.castHom hd (ZMod d) x = 0 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hh := map_natCast (ZMod.castHom hd (ZMod d)) x.val
    rw [ZMod.natCast_zmod_val] at hh
    rw [hh]
  simp only [Sieve.flag,hv]

lemma raw_project [NeZero M] [NeZero e] (he : e ∣ M) (hc : ∀ q ∈ U, q ∣ e) (x : ZMod M) :
    rawClean U x = rawClean U (ZMod.castHom he (ZMod e) x) := by
  refine prod_congr rfl fun q hq => ?_
  let _ : NeZero q := ⟨(Nat.pos_of_dvd_of_pos (hc q hq) (NeZero.pos e)).ne'⟩
  rw [raw_flag ((hc q hq).trans he),raw_flag (hc q hq),cast_reduce]

#print axioms raw_pair
#print axioms raw_split
#print axioms raw_flag
#print axioms raw_project

end ZwsAudit.PrimeMark
end
