import ZwsCheckQuintLine

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quint
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def sumForm (n a b d : ℕ) := ∑ p ∈ Ioc a b, form d (n-p)
def model (n a b : ℕ) := ∑ d ∈ band n, mob d * (localMass n d * sumForm n a b d)
def pulse5 (m : ℕ) := ∑ d ∈ m.divisors, mob d * form d m
def signal (n a b : ℕ) := ∑ p ∈ samples a b, logWeight p * pulse5 (n-p)

lemma thin (hn : 1 < n) (hm : 0 < m) (hu : m ≤ n) :
    pulse5 m = ∑ d ∈ band n, if d ∣ m then mob d * form d m else 0 := by
  rw [pulse5,← sum_filter]
  have h : (band n).filter (· ∣ m) ⊆ m.divisors :=
    fun _ hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hm.ne'⟩
  refine (sum_subset h ?_).symm
  intro d hd he
  rw [cleared hn hu (Nat.pos_of_mem_divisors hd) (fun v =>
    he (mem_filter.mpr ⟨v,(Nat.mem_divisors.mp hd).1⟩)),mul_zero]

lemma flip (hw : Window n a b) :
    signal n a b = ∑ d ∈ band n,
      mob d * ∑ p ∈ Ioc a b, sample n d p * form d (n-p) := by
  have hn := hw.large
  rw [signal,samples,sum_filter]
  simp_rw [mul_sum]
  rw [sum_comm (s:=band n)]
  refine sum_congr rfl fun p hp => ?_
  have hu := (mem_Ioc.mp hp).2
  have hv := hw.upper
  by_cases hp : p.Prime
  · rw [ite_eq_left hp,thin (by omega : 1<n) (by omega : 0<n-p) (Nat.sub_le ..),mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [sample]
    by_cases hd : d ∣ n-p <;> simp [hp,hd]
    ring
  simp [sample,hp]

theorem identity (hw : Window n a b) : signal n a b - model n a b = correction n a b := by
  rw [flip hw,model,correction,← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sub,lineError,sumForm,mul_sum,← sum_sub_distrib]
  simp only [residual,sub_mul]

theorem uniform (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ a b, Window n a b →
      |signal n a b - model n a b| ≤ asymPrice C n := by
  obtain ⟨D,hD,hr⟩ := rows g
  refine ⟨15728640*D,by positivity,?_⟩
  filter_upwards [hr] with n h a b hw
  rw [identity hw]
  exact error_bound hw hD.le (h a b hw)

#print axioms flip
#print axioms identity
#print axioms uniform

end ZwsAudit.Quint
end
