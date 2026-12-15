import ZwsCheckPrimeMarkTiltCut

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

lemma cast_reduce (hd : d ∣ e) (he : e ∣ M) (x : ZMod M) :
    ZMod.castHom hd (ZMod d) (ZMod.castHom he (ZMod e) x) =
      ZMod.castHom (hd.trans he) (ZMod d) x := by
  rw [← RingHom.comp_apply,ZMod.castHom_comp]

lemma unit_pair [NeZero d] [NeZero e] (h : Nat.Coprime d e) (f : ZMod d → ℝ) (g : ZMod e → ℝ) :
    (∑ u : (ZMod (d*e))ˣ,
      f (ZMod.castHom (dvd_mul_right d e) (ZMod d) (u:ZMod (d*e))) *
      g (ZMod.castHom (dvd_mul_left e d) (ZMod e) (u:ZMod (d*e))))/((d*e).totient:ℝ) =
      ((∑ u : (ZMod d)ˣ, f u)/(d.totient:ℝ))*((∑ u : (ZMod e)ˣ, g u)/(e.totient:ℝ)) := by
  let E := (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits
  have hx := E.toEquiv.sum_comp (fun u => f u.1 * g u.2)
  rw [Fintype.sum_prod_type] at hx
  simp only [← mul_sum,← sum_mul] at hx
  rw [div_mul_div_comm,Nat.totient_mul h,Nat.cast_mul]
  refine congrArg (· / ((d.totient:ℝ) * e.totient)) (Eq.trans ?_ hx)
  refine sum_congr rfl fun u _ => ?_
  change _ = f ((ZMod.chineseRemainder h) (u:ZMod (d*e))).1 *
    g ((ZMod.chineseRemainder h) (u:ZMod (d*e))).2
  rw [← ZMod.natCast_zmod_val (u:ZMod (d*e))]
  simp only [map_natCast]
  rfl

lemma unit_split [NeZero M] [NeZero d] [NeZero e] (hd : d ∣ M) (he : e ∣ M)
    (h : Nat.Coprime d e) (f : ZMod d → ℝ) (g : ZMod e → ℝ) :
    (∑ u : (ZMod M)ˣ, f (ZMod.castHom hd (ZMod d) (u:ZMod M)) *
      g (ZMod.castHom he (ZMod e) (u:ZMod M)))/(M.totient:ℝ) =
      ((∑ u : (ZMod d)ˣ, f u)/(d.totient:ℝ))*((∑ u : (ZMod e)ˣ, g u)/(e.totient:ℝ)) := by
  have hh := avg_unit_val (h.mul_dvd_of_dvd_of_dvd hd he) (fun x =>
    f (ZMod.castHom (dvd_mul_right d e) (ZMod d) x) *
    g (ZMod.castHom (dvd_mul_left e d) (ZMod e) x))
  simp only [cast_reduce] at hh
  exact hh.trans (unit_pair h f g)

#print axioms cast_reduce
#print axioms unit_pair
#print axioms unit_split

end ZwsAudit.PrimeMark
end
