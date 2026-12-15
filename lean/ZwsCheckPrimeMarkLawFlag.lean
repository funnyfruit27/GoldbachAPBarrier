import ZwsCheckPrimeMarkLawAvg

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

variable [NeZero M] [NeZero d]

lemma isUnit_survival (x : ZMod M) :
    IsUnit x ↔ Sieve.survives M.primeFactors x.val := by
  have hv := ZMod.isUnit_iff_coprime x.val M
  rw [ZMod.natCast_zmod_val] at hv
  rw [hv]
  constructor
  · intro h p hp hu
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
    exact h1.ne_one (Nat.eq_one_of_dvd_coprimes h hu h2)
  intro h
  rw [Nat.Coprime]
  by_contra he
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
  exact h p (Nat.mem_primeFactors.mpr ⟨hp,hd.trans (Nat.gcd_dvd_right ..),NeZero.ne _⟩)
    (hd.trans (Nat.gcd_dvd_left ..))

lemma unit_atom (n : ℕ) :
    (∑ u : (ZMod d)ˣ, if (u:ZMod d) = n then (1:ℝ) else 0)/(d.totient:ℝ) =
      localMass n d := by
  have hh := sum_unit_only (M:=d) (fun x => if x = n then (1:ℝ) else 0)
  rw [← hh,localMass]
  have hu (x : ZMod d) : (if IsUnit x then if x=n then (1:ℝ) else 0 else 0) =
      if x = n then (if IsUnit x then 1 else 0) else 0 := by split_ifs <;> rfl
  simp only [hu,sum_ite_eq',mem_univ,ite_true,ZMod.isUnit_iff_coprime]
  split <;> simp

omit [NeZero d] in
lemma flag_residue (hd : d ∣ M) (n : ℕ) (x : ZMod M) :
    Sieve.flag ((n:ZMod M)-x).val d =
      if ZMod.castHom hd (ZMod d) x = n then 1 else 0 := by
  have hv : d ∣ ((n:ZMod M)-x).val ↔ ZMod.castHom hd (ZMod d) x = n := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hh := map_natCast (ZMod.castHom hd (ZMod d)) ((n:ZMod M)-x).val
    rw [ZMod.natCast_zmod_val,map_sub,map_natCast] at hh
    rw [← hh,sub_eq_zero,eq_comm]
  simp only [Sieve.flag,hv]

lemma flag_average (hd : d ∣ M) (n : ℕ) :
    (∑ u : (ZMod M)ˣ, Sieve.flag ((n:ZMod M)-u).val d)/(M.totient:ℝ) =
      localMass n d := by
  simp only [flag_residue hd]
  exact (avg_units hd (fun x => if (x:ZMod d) = n then (1:ℝ) else 0)).trans (unit_atom n)

#print axioms isUnit_survival
#print axioms unit_atom
#print axioms flag_residue
#print axioms flag_average

end ZwsAudit.PrimeMark
end
