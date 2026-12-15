import ZwsCheckPrimeMarkPolarOrder
import ZwsCheckPrimeMarkPolarOrth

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
def MixSpace (n : ℕ) (α : ℝ) (s : Finset ι) (d e : ι → ℕ) :=
  ∀ i ∈ s, d i ∈ Icc 1 (powerAt n α) ∧ e i ∈ Icc 1 (powerAt n α)

def mixFixed (n : ℕ) (d e : ι → ℕ) (i j : ι) :=
  polarFixed n (d i) (d j) (e i) (e j)
def mixModel (n : ℕ) (d e : ι → ℕ) (Z : ℝ) (i j : ι) :=
  mixFixed n d e i j + (Z - capacityAt n/4)
def mixBase (n : ℕ) (d e : ι → ℕ) (i j : ι) :=
  polarBase n (d i) (d j) (e i) (e j)

theorem polar_lift (h0 : 0 ≤ α) (ha : α < 1/4) (hc : 0 < C) (hb : (C+1)*α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 3*n ≤ 8*p →
      ∀ (s : Finset ι) (d : ι → ℕ), (∀ i ∈ s, d i ∈ Icc 1 (powerAt n α)) →
        liftFloor s (fun i j => polarKernel n p (d i) (d j)) C := by
  filter_upwards [eventually_ge_atTop 1,ram_window ha,level_compare (by linarith : 0 < C+1) hb]
    with n hn hw hh p hp s d hd
  let X := powerAt n α
  let R := X*gateCut n
  have hx : X ∈ Icc 1 (powerAt n α) := mem_Icc.mpr ⟨power_one hn h0,le_rfl⟩
  have ht : 1 ≤ R := Nat.mul_pos (power_one hn h0) (hw _ hx).gpos
  have h1 : C ≤ log p / levelSum R - 1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ (level_pos ht)]
    exact (hh X hx (hw _ hx).gpos).trans (log_inner hn hp)
  refine lift_gram (Icc 1 R) (fun q => log p * Tune.ram 0 q)
    (fun q i => (roughForm n (d i) p).orthAt R q) ?_ h1 ?_
  · intro q hq
    rw [ram_zero (mem_Icc.mp hq).1]
    exact mul_nonneg (log_nn p) (Nat.cast_nonneg _)
  intro i hi j hj
  exact polar_orthogonal (hw _ (hd i hi)) (hw _ (hd j hj)) (mem_Icc.mp (hd i hi)).2
    (mem_Icc.mp (hd j hj)).2 p

lemma mix_decompose (n : ℕ) (s : Finset ι) (d e : ι → ℕ) (c : ι → ℝ) :
    quadEval s c (mixFixed n d e) =
      sigma n * ∑ p ∈ centralZone n, quadEval s c
        (fun i j => polarKernel n p (d i) (d j) * polarKernel n (n-p) (e i) (e j)) := by
  unfold mixFixed polarFixed
  rw [quad_eval_scale]
  exact congrArg (sigma n * ·) (quad_eval_sum s c (centralZone n)
    (fun p i j => polarKernel n p (d i) (d j) * polarKernel n (n-p) (e i) (e j)))

theorem mix_lower (h0 : 0 ≤ α) (ha : α < 1/4) (hc : 0 < C) (hb : (C+1)*α < 1) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ (s : Finset ι) (d e : ι → ℕ), MixSpace n α s d e →
      ∀ c : ι → ℝ, C^2 / 4 * capacityAt n * (∑ i ∈ s, c i)^2 ≤ quadEval s c (mixFixed n d e) := by
  obtain ⟨V,h1,h2,h3⟩ := slope_extra hc hb
  have hv := hc.trans h1
  filter_upwards [polar_lift (ι:=ι) h0 ha hv h3,zone_price h2,eventually_ge_atTop 2]
    with n hl hz hn ev s d e hs c
  rw [mix_decompose,capacityAt,mul_left_comm (C^2/4),mul_assoc (sigma n)]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hz.le (sq_nonneg _)).trans ?_)
    (zero_le_one.trans (sigma_ge hn ev))
  rw [mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_,hx,hy⟩ := zone_pair hp
  exact floor_double (hl _ hx s d (fun i hi => (hs i hi).1))
    (hl _ hy s e (fun i hi => (hs i hi).2)) hv.le c

#print axioms polar_lift
#print axioms mix_decompose
#print axioms mix_lower

end ZwsAudit.PrimeMark
end
