import ZwsCheckPrimeMarkRamTail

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

structure RamWindow (n D : ℕ) : Prop where
  large : 4096 ≤ n
  zpos : 1 ≤ tunedCut n
  dpos : 1 ≤ D
  valid : D * gateCut n ≤ standard n
  price : logPrices n

lemma RamWindow.gpos (hw : RamWindow n D) : 1 ≤ gateCut n :=
  Nat.one_le_pow _ _ hw.zpos

lemma RamWindow.dsmall (hw : RamWindow n D) : D ≤ standard n :=
  (Nat.le_mul_of_pos_right _ hw.gpos).trans hw.valid

lemma RamWindow.quota (hw : RamWindow n D) : 8*standard n * (D*gateCut n) ≤ n := by
  have h0 : standard n ^ 4 ≤ n := by rw [std_cut]; exact (Twins.brackets n 2).1
  refine (Nat.mul_le_mul_left _ hw.valid).trans ?_
  by_cases hh : 3 ≤ standard n
  · have ht : 8 ≤ standard n ^ 2 :=
      (by decide : (8:ℕ) ≤ 3^2).trans (Nat.pow_le_pow_left hh _)
    rw [mul_assoc,← sq]
    exact (Nat.mul_le_mul_right (standard n ^ 2) ht).trans ((show _ = standard n ^ 4 by ring).le.trans h0)
  have ht := Nat.mul_le_mul (Nat.mul_le_mul_left 8 (show standard n ≤ 2 by omega))
    (show standard n ≤ 2 by omega)
  exact ht.trans ((by norm_num : (8:ℕ)*2*2 ≤ 4096).trans hw.large)

theorem ram_window (ha : α < 1/4) : ∀ᶠ n : ℕ in atTop,
    ∀ D ∈ Icc 1 (powerAt n α), RamWindow n D := by
  obtain ⟨k,hk⟩ := extended_exists ha (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [hk,lattice_cut_below k,eventually_ge_atTop 4096,test_exists 1 0,
    edge_available] with n hh hl hn ht hc D hd
  have hz := (Nat.one_le_pow _ _ (by decide : 1 ≤ 2)).trans ht.2.2
  refine ⟨hn,hz,(mem_Icc.mp hd).1,?_,hc⟩
  exact (Nat.mul_le_mul (mem_Icc.mp hd).2 (hl.trans
    (Nat.le_self_pow (by decide : (11:ℕ) ≠ 0) _))).trans hh.2.1

def boundaryForm (n D p : ℕ) : DivForm Triplet where
  pool := latticeBox n D
  freq := latticeMod
  amp z := latticeWeight n z p
  pos _ h := lattice_pos h

lemma boundary_volume (hw : RamWindow n D) (p : ℕ) :
    (boundaryForm n D p).pool.card ≤ n ∧ (boundaryForm n D p).within n := by
  constructor
  · change (latticeBox n D).card ≤ n
    rw [latticeBox,card_product,card_product,Nat.card_Ioc,Nat.card_Icc,Nat.card_Icc,
      Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact (Nat.mul_le_mul_right _ (Nat.sub_le ..)).trans hw.quota
  intro z hz
  obtain ⟨h1,h2,h3,h4⟩ := lattice_info hz
  have ht := lcm_box (show z.2 ∈ atomBox D (gateCut n) from mem_product.mpr ⟨h3,h4⟩)
  have h5 := (mem_Icc.mp ht).1
  have h6 := (mem_Icc.mp ht).2
  exact (Nat.lcm_le_mul (hm:=(show 0 < z.1 by omega)) (hn:=h5)).trans
    ((Nat.mul_le_mul h2 h6).trans hw.quota)

#print axioms RamWindow.gpos
#print axioms RamWindow.dsmall
#print axioms RamWindow.quota
#print axioms ram_window
#print axioms boundary_volume

end ZwsAudit.PrimeMark
end
