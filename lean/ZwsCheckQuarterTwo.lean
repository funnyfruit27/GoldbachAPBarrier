import ZwsCheckQuarterShape
import ZwsCheckQuarterSelect

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quarter
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open ZwsAudit.Screened
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma disjoint_tags (hb : β < 1/4) :
    Disjoint (lights n m β) (big n m) :=
  disjoint_left.mpr fun _ hp hq =>
    (light_iff.mp hp).2.2.2.not_ge ((hb.trans (by norm_num [floorExp] : (1/4:ℝ)<floorExp)).trans (big_iff.mp hq).2.2.2).le

lemma heavies (hl : 0 < log n) (hr : r ∈ rows n) (hm : room n m) (hd : r ∣ m) :
    r ∈ big n m :=
  big_iff.mpr ⟨(x_line hl (row_line hr)).1,hd,hm.2.2.ne',row_floor hl hr⟩

lemma budget_products (hl : 0 < log n) (hm : room n m) (hb : β < 1/4) :
    coordinate n (product n m β) + (∑ q ∈ big n m, coordinate n q) ≤ 1 := by
  let U := lights n m β ∪ big n m
  have hu : U ⊆ m.primeFactors :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hp : ∀ q ∈ U, Nat.Prime q := fun _ h => (Nat.mem_primeFactors.mp (hu h)).1
  have hd : modulus U ∣ m :=
    (mod_dvd hp).mpr (fun q h => (Nat.mem_primeFactors.mp (hu h)).2.1)
  have h1 := (coord_mono hl (mod_pos hp) (Nat.le_of_dvd hm.2.2 hd)).trans hm.2.1
  rw [Screened.log_prod n hp,show U=lights n m β ∪ big n m from rfl,
    sum_union (disjoint_tags hb)] at h1
  rwa [log_product]

theorem two_heavy (hl : 0 < log n) (hr : r ∈ rows n)
    (hb : coordinate n r + β ≤ right) (hm : room n m) (hd : r ∣ m)
    (ha : bad n m α β) (hu : left ≤ coordinate n r + α) :
    (big n m).card ≤ 2 := by
  have hx := heavies hl hr hm hd
  have h1 := budget_products hl hm (disjoint_sizes hl (row_line hr) hb).1
  rw [← add_sum_erase _ (coordinate n) hx] at h1
  by_contra! h
  have h2 : (2:ℝ) ≤ ((big n m).erase r).card := by
    exact_mod_cast (show 2 ≤ ((big n m).erase r).card by rw [card_erase_of_mem hx];omega)
  have h3 := sum_le_sum (s:=(big n m).erase r) fun q hq =>
    (big_iff.mp (mem_of_mem_erase hq)).2.2.2.le
  rw [sum_const,nsmul_eq_mul] at h3
  unfold floorExp at h3
  unfold left at hu
  linarith only [ha.2,hu,h1,h2,h3]

#print axioms budget_products
#print axioms two_heavy

end ZwsAudit.Quarter
end
