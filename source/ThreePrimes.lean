-- Three true primes and a controlled fourth for almost every central parent.
-- Partial result. Build Window, RoughFourier and TwoPrimes first.
import TwoPrimes
import RoughFourier

-- TripleDFT
namespace Barycenter.Triple
open Finset Real Filter
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open scoped ComplexConjugate

lemma e_unit (α : ℝ) : e α * conj (e α) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_e]
  norm_num

lemma freq_zero {M d : ℕ} (hd : 0 < d) (hh : d < M) :
    ∑ a∈Icc 1 M,e ((a:ℝ)/M*d) = 0 := by
  have hm : 0 < M := by omega
  let x := e ((1:ℝ)/M*d)
  have hx : x ≠ 1 := by
    have he := rat_char (d:=d) (a:=1) hm (by simp)
    rw [Int.cast_one] at he
    exact fun h => (Nat.not_dvd_of_pos_of_lt hd hh) (he.mp h)
  have hp : x^M = 1 := by
    dsimp only [x]
    rw [e_pow,show (1:ℝ)/M*d*M=d by field_simp]
    simp
  have he : ∑ a∈Icc 1 M,e ((a:ℝ)/M*d) = ∑ a∈Icc 1 M,x^a := by
    apply sum_congr rfl
    intro a _
    dsimp only [x]
    rw [e_pow]
    congr 1
    ring
  rw [he,cycle_cut hp hx M]
  simp

lemma freq_gt {M i j : ℕ} (hi : i ∈ Icc 1 M) (hj : j ∈ Icc 1 M) (hij : j < i) :
    ∑ a∈Icc 1 M,e ((a:ℝ)/M*i)*conj (e ((a:ℝ)/M*j)) = 0 := by
  obtain ⟨_,h₁⟩ := mem_Icc.mp hi
  obtain ⟨h₂,_⟩ := mem_Icc.mp hj
  refine Eq.trans ?_ (freq_zero (d:=i-j) (M:=M) (by omega) (by omega))
  apply sum_congr rfl
  intro a _
  rw [show (a:ℝ)/M*i=(a:ℝ)/M*↑(i-j:ℕ)+(a:ℝ)/M*j by
    rw [Nat.cast_sub hij.le];ring,e_add,mul_assoc,e_unit,mul_one]

lemma freq_delta {M i j : ℕ} (hi : i ∈ Icc 1 M) (hj : j ∈ Icc 1 M) :
    ∑ a∈Icc 1 M,e ((a:ℝ)/M*i)*conj (e ((a:ℝ)/M*j)) = if i=j then (M:ℂ) else 0 := by
  rcases lt_trichotomy j i with h|h|h
  · rw [freq_gt hi hj h,ite_eq_right h.ne']
  · subst j
    simp [e_unit,Nat.card_Icc]
  rw [ite_eq_right h.ne]
  have he := congrArg (conj : ℂ → ℂ) (freq_gt hj hi h)
  simpa only [map_sum,map_mul,starRingEnd_self_apply,map_zero,mul_comm] using he

lemma fourier_energy {M : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 M) (w : ℕ → ℂ) :
    ∑ a∈Icc 1 M, ‖expSum w S ((a:ℝ)/M)‖^2 = (M:ℝ)*∑ i∈S, ‖w i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,expSum,map_sum]
  simp only [sum_mul]
  simp only [mul_sum,map_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  have he (j : ℕ) (hj : j∈S) :
      ∑ a∈Icc 1 M, w i * e ((a:ℝ)/M*i)*(conj (w j) * conj (e ((a:ℝ)/M*j))) =
        if i=j then (M:ℂ)*(w i*conj (w i)) else 0 := by
    simp_rw [mul_mul_mul_comm (w i) _ (conj (w j))]
    rw [← mul_sum,freq_delta (hS hi) (hS hj)]
    split
    · subst j; ring
    · simp
  rw [sum_congr rfl he,sum_ite_eq,ite_eq_left hi]

end
end Barycenter.Triple

-- TripleJoint
namespace Barycenter.Triple
open Finset Real Filter
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024


lemma shifted_energy {M : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 M) (w : ℕ → ℂ) (β : ℝ) :
    ∑ a∈Icc 1 M, ‖expSum w S ((a:ℝ)/M+β)‖^2 = (M:ℝ)*∑ i∈S, ‖w i‖^2 := by
  have eq (a : ℕ) : expSum w S ((a:ℝ)/M+β) =
      expSum (fun i => w i * e (β*i)) S ((a:ℝ)/M) := by
    apply sum_congr rfl
    intro i _
    rw [add_mul,e_add]
    ring
  simp_rw [eq]
  rw [fourier_energy hS]
  simp only [norm_mul,norm_e,mul_one]

def hat2 (M : ℕ) (T : ℕ → ℕ → ℂ) (α β : ℝ) :=
  expSum (fun m => expSum (T m) (Icc 1 M) β) (Icc 1 M) α

lemma energy2 (M : ℕ) (T : ℕ → ℕ → ℂ) :
    ∑ b∈Icc 1 M, ∑ a∈Icc 1 M, ‖hat2 M T ((a:ℝ)/M) ((b:ℝ)/M)‖^2 =
      (M:ℝ)^2 * ∑ m∈Icc 1 M, ∑ y∈Icc 1 M, ‖T m y‖^2 := by
  simp only [hat2,fourier_energy (S:=Icc 1 M) (M:=M) (Subset.refl _)]
  rw [← mul_sum,sum_comm]
  simp_rw [fourier_energy (S:=Icc 1 M) (M:=M) (Subset.refl _)]
  rw [← mul_sum,← mul_assoc,sq]

def count3 (S U : Finset ℕ) (f g h : ℕ → ℂ) (m y : ℕ) : ℂ :=
  ∑ i∈S, ∑ j∈U, ∑ r∈U,
    if m=i+j then (if y=i+r then f i*g j*h r else 0) else 0

lemma sum_fiber (M : ℕ) {m y : ℕ} (hm : m ∈ Icc 1 M) (hy : y ∈ Icc 1 M)
    (c : ℂ) (α β : ℝ) :
    (∑ n∈Icc 1 M, (∑ v∈Icc 1 M,
      (if n=m then (if v=y then c else 0) else 0)*e (β*v))*e (α*n)) =
      c*e (β*y)*e (α*m) := by
  rw [sum_eq_single_of_mem m hm (by intro n _ hn; simp [hn])]
  simp [ite_mul,hy]

lemma count_transform {M : ℕ} {S U : Finset ℕ}
    (hc : ∀ i∈S, ∀ j∈U, i+j ∈ Icc 1 M)
    (f g h : ℕ → ℂ) (α β : ℝ) :
    hat2 M (count3 S U f g h) α β =
      expSum f S (α+β)*expSum g U α*expSum h U β := by
  unfold hat2 expSum count3
  conv_lhs => simp only [sum_mul]
  conv_rhs =>
    lhs
    rw [sum_mul]
    simp only [mul_sum]
  conv_rhs => simp only [sum_mul]
  conv_rhs => simp only [mul_sum]
  rw [show (∑ n∈Icc 1 M, ∑ v∈Icc 1 M, ∑ i∈S, ∑ j∈U, ∑ r∈U,
      (if n=i+j then (if v=i+r then f i*g j*h r else 0) else 0)*e (β*v)*e (α*n)) =
      ∑ i∈S, ∑ j∈U, ∑ r∈U, ∑ n∈Icc 1 M, ∑ v∈Icc 1 M,
      (if n=i+j then (if v=i+r then f i*g j*h r else 0) else 0)*e (β*v)*e (α*n) from by
        simp_rw [sum_comm (s:=Icc 1 M) (t:=S)]
        simp_rw [sum_comm (s:=Icc 1 M) (t:=U)]]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro r hr
  simp_rw [← sum_mul]
  rw [sum_fiber M (hc i hi j hj) (hc i hi r hr)]
  simp only [Nat.cast_add,mul_add,add_mul,e_add]
  ring

end
end Barycenter.Triple

-- TripleError
namespace Barycenter.Triple
open Finset Real Filter
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

def small (S : Finset ℕ) (w : ℕ → ℂ) (L : ℝ) := ∀ n∈S, ‖w n‖ ≤ L
def close (S : Finset ℕ) (f g : ℕ → ℂ) (D : ℝ) := ∀ α : ℝ, ‖expSum f S α - expSum g S α‖ ≤ D

lemma mean_hat {M : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 M) {w : ℕ → ℂ} {L : ℝ}
    (h : small S w L) (β : ℝ) :
    ∑ a∈Icc 1 M, ‖expSum w S ((a:ℝ)/M+β)‖^2 ≤ ((M:ℝ)*L)^2 := by
  rw [shifted_energy hS]
  have hh : (S.card:ℝ) ≤ M := by
    exact_mod_cast (show S.card ≤ M by simpa [Nat.card_Icc] using card_le_card hS)
  have he : (∑ i∈S,‖w i‖^2) ≤ (M:ℝ)*L^2 := by
    refine (sum_le_sum (g:=fun _ => L^2)
      (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (h i hi) _)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    gcongr
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg M)).trans (by right; ring)

lemma prod_error {a b c d e' f : ℂ} {D : ℝ} (ha : ‖a-d‖ ≤ D)
    (hb : ‖b-e'‖ ≤ D) (hc : ‖c-f‖ ≤ D) :
    ‖a*b*c-d*e'*f‖^2 ≤
      3*D^2*(‖b‖^2*‖c‖^2+‖d‖^2*‖c‖^2+‖d‖^2*‖e'‖^2) := by
  have hd := (norm_nonneg _).trans ha
  have he : ‖a*b*c-d*e'*f‖ ≤ D*‖b‖*‖c‖ + ‖d‖*D*‖c‖ + ‖d‖*‖e'‖*D := by
    rw [show a*b*c-d*e'*f=(a-d)*b*c+d*(b-e')*c+d*e'*(c-f) by ring]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    simp only [norm_mul]
    gcongr
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  linarith only [sq_nonneg (D*‖b‖*‖c‖-‖d‖*D*‖c‖),sq_nonneg (D*‖b‖*‖c‖-‖d‖*‖e'‖*D),
    sq_nonneg (‖d‖*D*‖c‖-‖d‖*‖e'‖*D)]

lemma mean_pair {M : ℕ} {S U : Finset ℕ} (hS : S ⊆ Icc 1 M) (hU : U ⊆ Icc 1 M)
    {f g : ℕ → ℂ} {L : ℝ} (hf : small S f L) (hg : small U g L) (δ : ℕ → ℝ) :
    ∑ b∈Icc 1 M, ∑ a∈Icc 1 M,
      ‖expSum f S ((a:ℝ)/M+δ b)‖^2*‖expSum g U ((b:ℝ)/M)‖^2 ≤ ((M:ℝ)*L)^4 := by
  have he := mean_hat hU hg 0
  simp only [add_zero] at he
  simp_rw [← sum_mul]
  refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (mean_hat hS hf (δ b))
    (sq_nonneg _)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans (by right; ring)

theorem compare_energy {M : ℕ} {S U : Finset ℕ} (hm : 0 < M)
    (hS : S ⊆ Icc 1 M) (hU : U ⊆ Icc 1 M) (hc : ∀ i∈S, ∀ j∈U, i+j ∈ Icc 1 M)
    {w v : ℕ → ℂ} {L D : ℝ} (hw : small U w L) (hv : small U v L)
    (hs : small S v L) (h₁ : close S w v D) (h₂ : close U w v D) :
    ∑ m∈Icc 1 M, ∑ y∈Icc 1 M,
      ‖count3 S U w w w m y - count3 S U v v v m y‖^2 ≤ 9*D^2*(M:ℝ)^2*L^4 := by
  let T := fun m y => count3 S U w w w m y - count3 S U v v v m y
  have eq (α β : ℝ) : hat2 M T α β =
      expSum w S (α+β)*expSum w U α*expSum w U β -
      expSum v S (α+β)*expSum v U α*expSum v U β := by
    rw [← count_transform hc,← count_transform hc]
    simp only [T,hat2,expSum,sub_mul,sum_sub_distrib]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (M:ℝ)^2 by positivity)
  change (M:ℝ)^2 * (∑ m∈Icc 1 M, ∑ y∈Icc 1 M, ‖T m y‖^2) ≤ _
  rw [← energy2]
  simp_rw [eq]
  refine (sum_le_sum (s:=Icc 1 M) fun b _ => sum_le_sum (s:=Icc 1 M) fun a _ =>
    prod_error (h₁ ((a:ℝ)/M+(b:ℝ)/M)) (h₂ ((a:ℝ)/M)) (h₂ ((b:ℝ)/M))).trans ?_
  simp_rw [← mul_sum,sum_add_distrib]
  have h₃ := mean_pair hU hU hw hw (fun _ => 0)
  simp only [add_zero] at h₃
  have h₄ := mean_pair hS hU hs hw (fun b => (b:ℝ)/M)
  have h₅ := mean_pair hS hU hs hv (fun b => (b:ℝ)/M)
  rw [sum_comm] at h₅
  conv at h₅ =>
    lhs; arg 2; ext x; arg 2; ext y
    rw [add_comm]
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₃ h₄) h₅)
    (by positivity : 0 ≤ 3*D^2)).trans (by right; ring)

end
end Barycenter.Triple

-- TripleLower
namespace Barycenter.Sifting
open Finset Real
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
lemma low_density {B : ℕ → Finset ℕ} (ok : Ok B (Nat.primesLE 16))
    (four : ∀ l, (B l).card ≤ 4) :
    (1:ℝ)/200 ≤ ∏ l ∈ Nat.primesLE 16, (1-((B l).card:ℝ)/l) := by
  let g (l : ℕ) : ℚ := 1 - ((min 4 (l-1) : ℕ):ℚ)/l
  have low : (1:ℚ)/200 ≤ ∏ l ∈ Nat.primesLE 16, g l := by unfold g; decide +kernel
  rw [← Rat.cast_le (K:=ℝ)] at low
  push_cast at low
  apply low.trans
  apply prod_le_prod₀
  · intro i hi
    have h := (ok i hi).1.pos
    unfold g
    push_cast
    rw [sub_nonneg,div_le_iff₀ (by exact_mod_cast h : 0 < (i:ℝ)),one_mul]
    exact_mod_cast (min_le_of_right_le (Nat.sub_le i 1) : min 4 (i-1) ≤ i)
  intro i hi
  unfold g
  push_cast
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast le_min (four i) (Nat.le_sub_one_of_lt (ok i hi).2.2)

lemma density_floor {B : ℕ → Finset ℕ} {z : ℕ} (hz : 16 ≤ z) (ok : Ok B z.primesLE)
    (four : ∀ l, (B l).card ≤ 4) :
    1/(5400*(log z)^4) ≤ (dens B z.primesLE : ℝ) := by
  let P := Nat.primesLE 16
  let T := z.primesLE \ P
  have sub : P ⊆ z.primesLE := Nat.primesLE_mono hz
  have eq : P ∪ T = z.primesLE := union_sdiff_of_subset sub
  have hP := low_density (fun i hi => ok i (sub hi)) four
  have hs (l : ℕ) (h : l ∈ T) := (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2
  have hhi (l : ℕ) (h : l ∈ T) := (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).1
  have hlo (l : ℕ) (h : l ∈ T) : 16 < l := lt_of_not_ge fun hle =>
    (mem_sdiff.mp h).2 (Nat.mem_primesLE.mpr ⟨hle,hs l h⟩)
  have hT := high_density T hz hs hlo hhi
  unfold dens
  rw [← eq,prod_union disjoint_sdiff]
  push_cast
  rw [show 1/(5400*(log z)^4) = 1/200*(1/(27*(log z)^4)) by ring]
  refine mul_le_mul hP (hT.trans ?_) (by positivity) (le_trans (by norm_num) hP)
  apply prod_le_prod₀
  · intro l h
    have h' : (16:ℝ) < l := by exact_mod_cast hlo l h
    rw [sub_nonneg,div_le_iff₀ (by linarith : (0:ℝ)<l)]
    linarith
  intro l h
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_right (by exact_mod_cast four l) (by positivity)

end Barycenter.Sifting

namespace Barycenter.Triple
open Finset Real Filter
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open Sifting
def goodResidues (m y : ℕ) := m%2=0 ∧ y%2=0 ∧ (m%3=0 ∨ y%3=0 ∨ m%3=y%3)
def banned (m y l : ℕ) : Finset ℕ := {0,m%l,y%l}
lemma banned_bound (m y l : ℕ) : (banned m y l).card ≤ 3 := by
  have h := card_insert_le (m%l) ({y%l} : Finset ℕ)
  rw [card_singleton] at h
  exact (card_insert_le 0 _).trans (Nat.succ_le_succ h)

lemma banned_ok {m y : ℕ} (h : goodResidues m y) (z : ℕ) :
    Ok (banned m y) z.primesLE := by
  intro l hl
  have hp := (Nat.mem_primesLE.mp hl).2
  refine ⟨hp,?_,?_⟩
  · intro b hb
    simp only [banned,mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl|rfl
    exact hp.pos
    exact Nat.mod_lt _ hp.pos
    exact Nat.mod_lt _ hp.pos
  by_cases h₂ : l=2
  · subst l
    simp [banned,h.1,h.2.1]
  by_cases h₃ : l=3
  · subst l
    have he (a b : ℕ) : ({a,b} : Finset ℕ).card < 3 := by
      exact lt_of_le_of_lt (card_insert_le a _) (by simp)
    rcases h.2.2 with h|h|h
    · simpa [banned,h] using he 0 (y%3)
    · simpa [banned,h,insert_comm] using he (m%3) 0
    · simpa [banned,h] using he 0 (y%3)
  have := hp.two_le
  exact (banned_bound m y l).trans_lt (by omega)

def survivors (m y u t z : ℕ) :=
  leftOver (banned m y) (u+t+1) z \ leftOver (banned m y) (u+1) z

lemma population {m y u t z : ℕ} (h : goodResidues m y) (hz : 16 ≤ z)
    (h₁ : t ≤ u) (h₂ : u ≤ 12*t) (hs : z^88 ≤ t) :
    (t:ℝ)/(10800*(log z)^4) ≤ (survivors m y u t z).card := by
  let B := banned m y
  have hb : Ok B z.primesLE := banned_ok h z
  have hc := full_control B z _ (by omega) hb
    (fun _ hl => (Nat.mem_primesLE.mp hl).1)
    (fun l _ => (banned_bound m y l).trans (by decide))
  have e (N : ℕ) (hn : t≤N) :
      256 * |((leftOver B N z).card : ℚ) - (N:ℚ)*dens B z.primesLE| ≤
        (N:ℚ)*dens B z.primesLE := by
    have hh : 1*z^80*(z^2)^4 ≤ N := by rw [one_mul,← pow_mul,← pow_add]; exact hs.trans hn
    have hu := (hc 4 N 1 0 (by decide) (by simp) hh).2
    norm_num [Sifting.err,mainTerm,leftOver,Sifting.dens] at hu ⊢
    exact hu
  have e₁ := e (u+1) (by omega)
  have e₂ := e (u+t+1) (by omega)
  have h₀ : 0 ≤ dens B z.primesLE := (dens_bounds hb).1
  have he : (u:ℚ) ≤ 12*t := by exact_mod_cast h₂
  have ht : (1:ℚ) ≤ t := by
    exact_mod_cast (one_le_pow₀ (show 1≤z by omega) : 1 ≤ z^88).trans hs
  have hsub : (leftOver B (u+t+1) z).card ≤
      (survivors m y u t z).card + (leftOver B (u+1) z).card := by
    unfold survivors
    refine le_trans (card_le_card ?_) (card_union_le (leftOver B (u+t+1) z \ leftOver B (u+1) z)
      (leftOver B (u+1) z))
    intro a ha
    by_cases hh : a ∈ leftOver B (u+1) z
    · exact mem_union_right _ hh
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hh⟩)
  have hq : (t:ℚ)*dens B z.primesLE ≤ 2*(survivors m y u t z).card := by
    have he' : ((leftOver B (u+t+1) z).card:ℚ) ≤
        (survivors m y u t z).card + ((leftOver B (u+1) z).card:ℚ) := by exact_mod_cast hsub
    push_cast at e₁ e₂
    linarith only [e₁,e₂,he',mul_le_mul_of_nonneg_right he h₀,
      mul_le_mul_of_nonneg_right ht h₀,h₀,
      le_abs_self (((leftOver B (u+1) z).card:ℚ) - (u+1)*dens B z.primesLE),
      neg_le_abs (((leftOver B (u+t+1) z).card:ℚ) - (u+t+1)*dens B z.primesLE)]
  rw [← Rat.cast_le (K:=ℝ)] at hq
  push_cast at hq
  have hl := density_floor hz hb fun l => (banned_bound m y l).trans (by decide)
  rw [show (t:ℝ)/(10800*(log z)^4) = (t:ℝ)*(1/(5400*(log z)^4))/2 by ring]
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) t)]

end
end Barycenter.Triple

-- TripleBox
namespace Barycenter.Triple
open Finset Real Filter
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open Sifting

def box (t u m y : ℕ) :=
  16 ≤ t ∧ 16*t ≤ m ∧ m ≤ 20*t ∧ m ≤ 2*y+12 ∧ 2*y ≤ 3*m+12 ∧
    (y ≤ m ∧ u=6*t ∨ m ≤ y ∧ u=11*t)

def whole (t : ℕ) := Icc 1 (32*t)
def segment (t u : ℕ) := Ioc u (u+t)

lemma inside {t u m y q : ℕ} (h : box t u m y) (hq : q ∈ segment t u) :
    q ∈ whole t ∧ q < m ∧ q < y ∧ Mid m q ∧
      m-q ∈ whole t ∧ y-q ∈ whole t ∧ y-q < m ∧ 1 < m-(y-q) := by
  unfold box at h
  unfold whole Mid
  rw [segment,mem_Ioc] at hq
  simp only [mem_Icc]
  omega

def restricted (t u m y : ℕ) (w : ℕ → ℂ) : ℂ :=
  ∑ q∈segment t u, w q*w (m-q)*w (y-q)

lemma fiber_eq {t u m y : ℕ} (h : box t u m y) (w : ℕ → ℂ) :
    count3 (segment t u) (whole t) w w w m y = restricted t u m y w := by
  apply sum_congr rfl
  intro q hq
  obtain ⟨_,h₁,h₂,_,h₃,h₄,_⟩ := inside h hq
  rw [sum_eq_single_of_mem (m-q) h₃, sum_eq_single_of_mem (y-q) h₄,
    ite_eq_left (show m=q+(m-q) by omega),ite_eq_left (show y=q+(y-q) by omega)]
  · intro r _ hne
    simp [show y≠q+r by omega]
  intro j _ hne
  simp [show m≠q+j by omega]

def valid (t u m y : ℕ) (P : ℕ → Prop) [DecidablePred P] :=
  (segment t u).filter fun q => P q ∧ P (m-q) ∧ P (y-q)

lemma survivors_in {t u m y z : ℕ} (h : box t u m y) :
    survivors m y u t z ⊆ valid t u m y (avoid z.primesLE) := by
  intro q hq
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hq
  obtain ⟨h₁,h₃,h₄⟩ := mem_filter.mp h₁
  have h₂' : ¬q∈range (u+1) := fun hh => h₂ (mem_filter.mpr ⟨hh,h₃,h₄⟩)
  rw [mem_range] at h₁ h₂'
  have hq' : q ∈ segment t u := mem_Ioc.mpr ⟨by omega,by omega⟩
  obtain ⟨_,hm,hy,_⟩ := inside h hq'
  refine mem_filter.mpr ⟨hq',?_,?_,?_⟩
  · intro l hl hd
    exact h₄ l hl (by simp [banned,Nat.mod_eq_zero_of_dvd hd])
  · intro l hl hd
    have hh : q%l=m%l := ((Nat.modEq_iff_dvd' hm.le).mpr hd)
    exact h₄ l hl (by simp [banned,hh])
  · intro l hl hd
    have hh : q%l=y%l := ((Nat.modEq_iff_dvd' hy.le).mpr hd)
    exact h₄ l hl (by simp [banned,hh])

lemma rough_weight {t u m y z : ℕ} (h : box t u m y) (hg : goodResidues m y)
    (hz : 16 ≤ z) (hs : z^88 ≤ t) :
    (t:ℝ)/(10800*(log z)^4) ≤ ‖count3 (segment t u) (whole t)
      (rwgt z.primesLE) (rwgt z.primesLE) (rwgt z.primesLE) m y‖ := by
  rw [fiber_eq h]
  have he : restricted t u m y (rwgt z.primesLE) =
      ((valid t u m y (avoid z.primesLE)).card:ℂ) := by
    unfold restricted
    conv_rhs => rw [← nsmul_one,← sum_const,valid,sum_filter]
    apply sum_congr rfl
    intro q _
    unfold rwgt
    by_cases h₁ : avoid z.primesLE q <;> by_cases h₂ : avoid z.primesLE (m-q) <;>
      by_cases h₃ : avoid z.primesLE (y-q) <;> simp [*]
  rw [he,Complex.norm_natCast]
  have hh := h
  unfold box at hh
  exact (population hg hz (u:=u) (by omega) (by omega) hs).trans
    (by exact_mod_cast card_le_card (survivors_in (z:=z) h))

lemma psmall {t : ℕ} (ht : 16 ≤ t) (z : ℕ) : small (whole t) (pwgt z) (4*log t) := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
  have hp : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hu : (1:ℝ) ≤ i := by exact_mod_cast h₁
  have hlog := log_nonneg hp
  refine (weighted_norm z _).trans ?_
  unfold primeOnly
  split
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hu)]
    have he : (i:ℝ) ≤ (t:ℝ)^4 := by
      have h' : (16:ℝ) ≤ t := by exact_mod_cast ht
      refine le_trans (by exact_mod_cast h₂ : (i:ℝ) ≤ 32*t) ?_
      rw [show (4:ℕ)=3+1 by decide,pow_succ]
      exact mul_le_mul_of_nonneg_right (le_trans (by norm_num : (32:ℝ) ≤ 16^3)
        (pow_le_pow_left₀ (by norm_num) h' 3)) (by positivity)
    have hh := log_le_log (by linarith : (0:ℝ) < i) he
    rwa [Real.log_pow,show ((4:ℕ):ℝ)=4 by norm_num] at hh
  simp only [norm_zero]; positivity

lemma prime_weight {t u m y : ℕ} (h : box t u m y) (z : ℕ) :
    ‖count3 (segment t u) (whole t) (pwgt z) (pwgt z) (pwgt z) m y‖ ≤
      ((valid t u m y Nat.Prime).card:ℝ)*(4*log t)^3 := by
  rw [fiber_eq h]
  have he : restricted t u m y (pwgt z) =
      ∑ i∈valid t u m y Nat.Prime, pwgt z i * pwgt z (m-i) * pwgt z (y-i) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hne
    have hh : ¬(i.Prime ∧ (m-i).Prime ∧ (y-i).Prime) :=
      fun hp => hne (mem_filter.mpr ⟨hi,hp⟩)
    unfold pwgt primeOnly
    split_ifs <;> simp
    tauto
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨ha,_,_,_,hb,hc,_⟩ := inside h (mem_filter.mp hi).1
  have hs := psmall h.1 z
  rw [norm_mul,norm_mul,pow_succ,pow_two]
  exact mul_le_mul (mul_le_mul (hs i ha) (hs _ hb) (norm_nonneg _)
    ((norm_nonneg _).trans (hs i ha))) (hs _ hc) (norm_nonneg _) (mul_self_nonneg _)

end
end Barycenter.Triple

-- TripleScale
namespace Barycenter.Triple
open Finset Real Filter
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024


def discrepancy (t u z m y : ℕ) : ℝ :=
  ‖count3 (segment t u) (whole t) (rwgt z.primesLE) (rwgt z.primesLE) (rwgt z.primesLE) m y -
     count3 (segment t u) (whole t) (pwgt z) (pwgt z) (pwgt z) m y‖

def scaleD (t A : ℕ) := 1024000*((t:ℝ)/(log t)^A)
def ready (t A z : ℕ) :=
  16 ≤ t ∧ 2 ≤ log t ∧ 16 ≤ z ∧ z^88 ≤ t ∧
    ∀ N : ℕ, t ≤ N → N ≤ 32*t → close (Icc 1 N) (rwgt z.primesLE) (pwgt z) (scaleD t A)

lemma select_z (A : ℕ) : ∀ᶠ t : ℕ in atTop, ∃ z : ℕ, ready t A z := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 (primes_fourier A)
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 16,level_exists A] with t ht ht' h
  obtain ⟨z,k,hk⟩ := h
  have hw := hk t le_rfl (by omega)
  have hz := hw.1
  have hl := hw.2.1
  have hp : 0 < log t := by linarith
  refine ⟨z,ht',hl,hz,(Nat.pow_le_pow_right (by omega) (by omega : 88 ≤ k+200)).trans
    hw.2.2.2.2.2,?_⟩
  intro N hn hn' α
  have hlog := log_le_log (by positivity : (0:ℝ)<t) (by exact_mod_cast hn : (t:ℝ)≤N)
  refine (h₀ N (ht.trans hn) z k (hk N hn (by omega)) α).trans ?_
  have he : (N:ℝ) ≤ 32*t := by exact_mod_cast hn'
  calc
    _ ≤ 32000*((32*(t:ℝ))/(log t)^A) := by gcongr
    _ = scaleD t A := by unfold scaleD; ring

lemma split_sum {u v : ℕ} (hu : 1 ≤ u) (hv : u ≤ v) (w : ℕ → ℂ) (α : ℝ) :
    expSum w (Ioc u v) α = expSum w (Icc 1 v) α - expSum w (Icc 1 u) α := by
  rw [eq_sub_iff_add_eq]
  have he : Ioc u v ∪ Icc 1 u = Icc 1 v := by
    ext i; simp only [mem_union,mem_Ioc,mem_Icc]; omega
  have hd : Disjoint (Ioc u v) (Icc 1 u) := by
    rw [disjoint_left]
    intro i hi hj
    have := mem_Ioc.mp hi
    have := mem_Icc.mp hj
    omega
  unfold expSum
  rw [← sum_union hd,he]

lemma segment_close {t u A z : ℕ} (h : ready t A z) (hu : t ≤ u) (hv : u ≤ 12*t) :
    close (segment t u) (rwgt z.primesLE) (pwgt z) (2*scaleD t A) := by
  have ht := h.1
  intro α
  unfold segment
  rw [split_sum (by omega) (by omega),split_sum (by omega : 1 ≤ u) (by omega),sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add
    (h.2.2.2.2 (u+t) (by omega) (by omega) α) (h.2.2.2.2 u hu (by omega) α)).trans (by linarith))

lemma discrepancy_energy {t u A z : ℕ} (h : ready t A z) (hu : t ≤ u) (hv : u ≤ 12*t) :
    ∑ m∈Icc 1 (100*t), ∑ y∈Icc 1 (100*t), discrepancy t u z m y ^ 2 ≤
       9*(2*scaleD t A)^2*((100*t:ℕ):ℝ)^2*(4*log t)^4 := by
  have ht := h.1
  have hl := h.2.1
  have hs : segment t u ⊆ whole t := by
    intro i hi
    have := mem_Ioc.mp hi
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hw : whole t ⊆ Icc 1 (100*t) := Icc_subset_Icc le_rfl (by omega)
  have hc (i : ℕ) (hi : i∈segment t u) (j : ℕ) (hj : j∈whole t) :
      i+j ∈ Icc 1 (100*t) := by
    have := mem_Icc.mp (hs hi)
    have := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hr : small (whole t) (rwgt z.primesLE) (4*log t) := by
    intro i _
    unfold rwgt
    split <;> simp only [norm_one,norm_zero] <;> linarith
  refine compare_energy (by omega) (hs.trans hw) hw hc hr (psmall ht z)
    (fun _ hi => psmall ht z _ (hs hi)) (segment_close h hu hv) ?_
  intro α
  have hx := h.2.2.2.2 (32*t) (by omega) le_rfl α
  exact hx.trans (by linarith [(norm_nonneg _).trans hx])

end
end Barycenter.Triple

-- TripleScarce
namespace Barycenter.Triple
open Finset Real Filter
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024


def floorT (t : ℕ) := (t:ℝ)/(21600*(log t)^4)
def abundant (t u m y : ℕ) :=
  (t:ℝ) ≤ 1382400*(log t)^7*((valid t u m y Nat.Prime).card:ℝ)

lemma enough {t u m y z A : ℕ} (h : ready t A z) (hb : box t u m y) (hg : goodResidues m y)
    (he : discrepancy t u z m y ≤ floorT t) : abundant t u m y := by
  obtain ⟨ht,hl,hz,hxz,_⟩ := h
  have hp : 0 < log z := log_pos (by exact_mod_cast (show 1<z by omega))
  have hp' : 0 < log t := by linarith
  have hu : z ≤ t := (Nat.le_self_pow (by decide : (88:ℕ) ≠ 0) z).trans hxz
  have hv : log z ≤ log t := log_le_log (by positivity) (by exact_mod_cast hu)
  have hmain := rough_weight hb hg hz hxz
  have htrue := prime_weight hb z
  unfold discrepancy floorT at he
  have hn := hmain.trans ((norm_le_norm_sub_add _ _).trans (add_le_add he htrue))
  have hl' : (t:ℝ)/(10800*(log t)^4) ≤ (t:ℝ)/(10800*(log z)^4) := by gcongr
  have he' : (t:ℝ)/(21600*(log t)^4) ≤
      ((valid t u m y Nat.Prime).card:ℝ)*(4*log t)^3 := by
    rw [show (t:ℝ)/(10800*(log t)^4)=2*((t:ℝ)/(21600*(log t)^4)) by ring] at hl'
    linarith
  rw [div_le_iff₀ (by positivity)] at he'
  unfold abundant
  exact he'.trans_eq (by ring)

def grid (t : ℕ) := (Icc 1 (100*t)) ×ˢ (Icc 1 (100*t))
def scarceGrid (t u : ℕ) := (grid t).filter fun x =>
    box t u x.1 x.2 ∧ goodResidues x.1 x.2 ∧ ¬abundant t u x.1 x.2

lemma global_bound {t u z A : ℕ} (h : ready t A z) (hu : t ≤ u) (hv : u ≤ 12*t) :
    ((scarceGrid t u).card:ℝ) * floorT t ^ 2 ≤
      9*(2*scaleD t A)^2*((100*t:ℕ):ℝ)^2*(4*log t)^4 := by
  let f := fun x : ℕ × ℕ => discrepancy t u z x.1 x.2 ^ 2
  have hp := h.2.1
  have he : 0 ≤ floorT t := by unfold floorT; positivity
  have hh (x : ℕ × ℕ) (hx : x∈scarceGrid t u) : floorT t^2 ≤ f x := by
    obtain ⟨_,hb,hg,hn⟩ := mem_filter.mp hx
    exact pow_le_pow_left₀ he (le_of_not_ge fun hh => hn (enough h hb hg hh)) _
  have h₁ := (sum_le_sum hh).trans (sum_le_sum_of_subset_of_nonneg
    (show scarceGrid t u ⊆ grid t from filter_subset _ _) (fun x _ _ => sq_nonneg _))
  rw [sum_const,nsmul_eq_mul,grid,sum_product] at h₁
  exact h₁.trans (discrepancy_energy h hu hv)

lemma constants {T L : ℝ} (ht : 0 < T) (hl : 10^32 ≤ L) (A : ℕ) :
    2*(9*(2*(1024000*(T/L^(A+7))))^2*(100*T)^2*(4*L)^4) ≤
      T^2/L^A*(T/(21600*L^4))^2 := by
  have hp : 0 < L := by linarith
  have hh := one_le_pow₀ (show 1 ≤ L by linarith) (n:=A)
  rw [pow_add]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg L)]

lemma few_per_window (A : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 12*t →
      2*((scarceGrid t u).card:ℝ) ≤ (t:ℝ)^2/(log t)^A := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [select_z (A+7),he.eventually_ge_atTop (10^32)] with t hh hl
  obtain ⟨z,hz⟩ := hh
  intro u hu hv
  have hp := hz.1
  have hl' : 10^32 ≤ log t := hl
  have hlog : 0 < log t := by linarith
  have he' := global_bound hz hu hv
  rw [Nat.cast_mul,Nat.cast_ofNat] at he'
  apply le_of_mul_le_mul_right _ (show 0 < floorT t ^ 2 by unfold floorT; positivity)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left he' (by norm_num : (0:ℝ) ≤ 2)).trans
    (constants (by positivity : (0:ℝ) < t) hl' A)

end
end Barycenter.Triple

-- TriplePick
namespace Barycenter.Triple
open Finset Real Filter
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open Twin

def unruly (m : ℕ) := (Icc 1 m).filter fun i => (log m)^10 < omegaWeight i

lemma unruly_mass {m : ℕ} (hm : 16 ≤ m) :
    ((unruly m).card:ℝ)*(log m)^8 ≤ exp 514 * m := by
  have hl : 0 < log m := log_pos (by exact_mod_cast (show 1 < m by omega))
  have h (i : ℕ) (hi : i∈unruly m) : (log m)^10 ≤ F i*m := by
    obtain ⟨hi,hv⟩ := mem_filter.mp hi
    have hp := mem_Icc.mp hi
    refine hv.le.trans ?_
    unfold F
    have h₀ : (0:ℝ)< i := by exact_mod_cast hp.1
    rw [div_mul_eq_mul_div,le_div_iff₀ h₀]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hp.2) (by unfold omegaWeight; positivity)
  have hs := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,← sum_mul] at hs
  have hu := sum_le_sum_of_subset_of_nonneg (show unruly m ⊆ Icc 1 m from filter_subset _ _)
    (fun i _ _ => f_pos i)
  apply le_of_mul_le_mul_right _ (pow_pos hl 2)
  linarith [mul_le_mul_of_nonneg_right (hu.trans (product_weight hm)) (Nat.cast_nonneg (α:=ℝ) m)]


lemma mild_of {m i : ℕ} (hi : i ≤ m) (hi' : 1 < i) (hr : i ∉ unruly m) :
    (i.primeFactorsList.length:ℝ) ≤ 16*log (log m) := by
  have h : omegaWeight i ≤ (log m)^10 := le_of_not_gt (fun he =>
    hr (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hi⟩,he⟩))
  have hp : 0 < omegaWeight i := by unfold omegaWeight; positivity
  have he := Real.log_le_log hp h
  unfold omegaWeight at he
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat] at he
  have hl : 5/8 ≤ log (15/8) := by
    rw [show (15/8:ℝ)=3*5/2^3 by norm_num,Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Nat.cast_ofNat]
    linarith [Real.log_three_gt_d9,Real.log_five_gt_d9,Real.log_two_lt_d9]
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) i.primeFactorsList.length)]


lemma small_unruly :
    ∀ᶠ m : ℕ in atTop, 40000000*(((unruly m).card:ℝ)+1)*(log m)^7 < (m:ℝ) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hg.eventually_gt_atTop (40000000*(exp 514+1)),
    eventually_ge_atTop (16:ℕ),(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      ((isLittleO_log_rpow_rpow_atTop (8:ℝ) zero_lt_one).tendsto_div_nhds_zero.eventually
        (gt_mem_nhds zero_lt_one))] with m hl hm hs
  change 40000000*(exp 514+1) < log m at hl
  have hp : 0 < log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  change (log m)^(8:ℝ)/(m:ℝ)^(1:ℝ) < 1 at hs
  rw [Real.rpow_one,show (8:ℝ)=((8:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    div_lt_one (by positivity)] at hs
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith [unruly_mass hm,mul_lt_mul_of_pos_right hl (by positivity : (0:ℝ)< m)]

def Three (m y : ℕ) :=
  ∃ q r : ℕ, Pair m q ∧ r < m ∧ r.Prime ∧ 1 < m-r ∧ q ≠ r ∧ Mid m q ∧ q+r=y ∧
    ((m-r).primeFactorsList.length:ℝ) ≤ 16*log (log m)

lemma pick_three {t u m y : ℕ} (h : box t u m y) (ha : abundant t u m y)
    (hs : 40000000*(((unruly m).card:ℝ)+1)*(log m)^7 < (m:ℝ)) : Three m y := by
  let S := valid t u m y Nat.Prime
  let B := S.filter fun i => m-(y-i) ∈ unruly m
  have hb : B.card ≤ (unruly m).card := by
    apply card_le_card_of_injOn (fun i => m-(y-i)) (fun _ h => (mem_filter.mp h).2)
    intro i hi j hj eq
    have h₁ := inside h (mem_filter.mp (mem_filter.mp hi).1).1
    have h₂ := inside h (mem_filter.mp (mem_filter.mp hj).1).1
    dsimp at eq
    omega
  have hn : ¬ S ⊆ insert (y/2) B := by
    intro hh
    have hc := (card_le_card hh).trans ((card_insert_le _ _).trans (Nat.succ_le_succ hb))
    have hd : (S.card:ℝ) ≤ ((unruly m).card:ℝ)+1 := by exact_mod_cast hc
    have ht := h.1
    have hm := h.2.1
    have hh' : (m:ℝ) ≤ 20*t := by exact_mod_cast h.2.2.1
    have hp : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    have hl := log_nonneg hp
    have hj : log t ≤ log m := log_le_log (by positivity) (by exact_mod_cast (show t ≤ m by omega))
    have he : (t:ℝ) ≤ 1382400*(log m)^7*(((unruly m).card:ℝ)+1) :=
      ha.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hj 7)
        (by norm_num)) hd (Nat.cast_nonneg _) (by have := hl.trans hj; positivity))
    linarith [show 0 ≤ (log m)^7*(((unruly m).card:ℝ)+1) by have := hl.trans hj; positivity]
  obtain ⟨q,hq,hb'⟩ := not_subset.mp hn
  obtain ⟨hq,h₁,h₂,h₃⟩ := mem_filter.mp hq
  obtain ⟨_,h₄,h₅,h₆,_,_,h₇,h₈⟩ := inside h hq
  rw [mem_insert,not_or] at hb'
  have hr : m-(y-q) ∉ unruly m := fun hh => hb'.2 (mem_filter.mpr
    ⟨mem_filter.mpr ⟨hq,h₁,h₂,h₃⟩,hh⟩)
  exact ⟨q,y-q,⟨h₄,h₁,h₂⟩,h₇,h₃,h₈,by omega,h₆,by omega,mild_of (Nat.sub_le _ _) h₈ hr⟩

end
end Barycenter.Triple

-- TripleMap
namespace Barycenter.Triple
open Finset Real Filter
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

def failures (t : ℕ) := scarceGrid t (6*t) ∪ scarceGrid t (11*t)

theorem few_failures (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((failures t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 := by
  filter_upwards [few_per_window A,eventually_ge_atTop 16] with t h ht
  have h₁ := h (6*t) (by omega) (by omega)
  have h₂ := h (11*t) (by omega) (by omega)
  have hp : 0 < log t := log_pos (by exact_mod_cast (show 1 < t by omega))
  rw [← le_div_iff₀ (by positivity)]
  exact le_trans (by exact_mod_cast card_union_le (scarceGrid t (6*t)) (scarceGrid t (11*t)) :
    ((failures t).card:ℝ) ≤ (scarceGrid t (6*t)).card + ((scarceGrid t (11*t)).card:ℝ)) (by linarith)

theorem three_grid :
    ∀ᶠ t : ℕ in atTop, ∀ m y : ℕ, 16*t ≤ m → m ≤ 20*t → m ≤ 2*y+12 → 2*y ≤ 3*m+12 →
      goodResidues m y → (m,y)∉failures t → Three m y := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp small_unruly
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop 16] with t ht ht' m y hm hm' hy hy' hg hf
  have hi : (m,y)∈grid t := mem_product.mpr
    ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  rcases le_total y m with h|h
  · have hb : box t (6*t) m y := ⟨ht',hm,hm',hy,hy',Or.inl ⟨h,rfl⟩⟩
    refine pick_three hb ?_ (ha m (by omega))
    by_contra hc
    exact hf (mem_union_left _ (mem_filter.mpr ⟨hi,hb,hg,hc⟩))
  have hb : box t (11*t) m y := ⟨ht',hm,hm',hy,hy',Or.inr ⟨h,rfl⟩⟩
  refine pick_three hb ?_ (ha m (by omega))
  by_contra hc
  exact hf (mem_union_right _ (mem_filter.mpr ⟨hi,hb,hg,hc⟩))

def cases14 := range 2 ×ˢ range 7
def tested (t : ℕ) := ((Ico (8*t) (10*t)) ×ˢ range (10*t)).filter fun x => Mid x.1 x.2
def offset (n p e j : ℕ) := (2*n+2*e,4*p+2*e+2*j-6)
def missed (t : ℕ) := cases14.biUnion fun a =>
  (tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ failures t

lemma missed_count {t : ℕ} (ht : 16 ≤ t) : (missed t).card ≤ 14*(failures t).card := by
  have h (a : ℕ × ℕ) (_ : a∈cases14) :
      ((tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ failures t).card ≤ (failures t).card := by
    apply card_le_card_of_injOn (fun x : ℕ × ℕ => offset x.1 x.2 a.1 a.2) (fun _ h => (mem_filter.mp h).2)
    intro x hx y hy he
    obtain ⟨hx,h₁⟩ := mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨hy,h₂⟩ := mem_filter.mp (mem_filter.mp hy).1
    have h₃ := mem_Ico.mp (mem_product.mp hx).1
    have h₄ := mem_Ico.mp (mem_product.mp hy).1
    unfold Mid at h₁ h₂
    simp only [offset,Prod.mk.injEq] at he
    apply Prod.ext <;> omega
  have hh := (card_biUnion_le (s:=cases14) (t:=fun a =>
    (tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ failures t)).trans (sum_le_sum h)
  rw [sum_const,smul_eq_mul,show cases14.card=14 by unfold cases14; simp] at hh
  exact hh

theorem few_missed (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((missed t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [few_failures (A+1),he.eventually_ge_atTop 14,
    eventually_ge_atTop 16] with t h hl ht
  change 14 ≤ log t at hl
  have hp : 0 < log t := by linarith
  have hm : ((missed t).card:ℝ) ≤ 14*(failures t).card := by exact_mod_cast missed_count ht
  rw [pow_succ] at h
  exact (mul_le_mul_of_nonneg_right hm (pow_nonneg hp.le A)).trans
    (by linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ ((failures t).card:ℝ)*(log t)^A by positivity)])

end
end Barycenter.Triple

-- TripleEvery
namespace Barycenter.Triple
open Finset Real Filter
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024


def regular (m y : ℕ) := m%3 = 0 ∨ y%3 = 0 ∨ m%3 = y%3

theorem simultaneous :
    ∀ᶠ t : ℕ in atTop, ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉missed t →
      ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
        regular (2*n+2*e) (4*p+2*e+2*j-6) → Three (2*n+2*e) (4*p+2*e+2*j-6) := by
  filter_upwards [three_grid,eventually_ge_atTop 16] with t h ht n p hn hn' hm hf e j he hj hg
  have hh := hm
  unfold Mid at hh
  have hx : (n,p) ∈ tested t := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨hn,hn'⟩,mem_range.mpr (by omega)⟩,hm⟩
  refine h _ _ (by omega) (by omega) (by omega) (by omega)
    ⟨by omega,by omega,hg⟩ ?_
  intro h₁
  exact hf (mem_biUnion.mpr ⟨(e,j),mem_product.mpr
    ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,mem_filter.mpr ⟨hx,h₁⟩⟩)

theorem near_two :
    ∀ᶠ t : ℕ in atTop, ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉missed t →
      ∀ e : ℕ, e ≤ 1 → ∃ y, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*n+2*e)%3=y%3 ∧ Three (2*n+2*e) y := by
  filter_upwards [simultaneous,eventually_ge_atTop 16] with t h ht n p hn hn' hm hf e he
  let j := 4 - ((2*p+e+1+(2*n+2*e))%3)
  have hh := hm
  unfold Mid at hh
  have hg : (2*n+2*e)%3=(4*p+2*e+2*j-6)%3 := by unfold j; omega
  exact ⟨4*p+2*e+2*j-6,by unfold Nat.dist j; omega,hg,
    h n p hn hn' hm hf e j he (by unfold j; omega) (Or.inr (Or.inr hg))⟩

end
end Barycenter.Triple

-- TripleActual
namespace Barycenter.Triple
open Finset Real Filter
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open Diagonal

def actual (t : ℕ) := (tested t).filter fun x => Even x.1 ∧ Pair x.1 x.2

lemma square {t : ℕ} (ht : 64 ≤ t) :
    (Diagonal.slice (t/4+1)).card^2 ≤ (actual t).card := by
  rw [pow_two,← card_product]
  apply card_le_card_of_injOn (fun x : ℕ × ℕ => (x.1+x.2,x.1))
  · rintro ⟨p,s⟩ h
    obtain ⟨hp,hs⟩ := mem_product.mp h
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    obtain ⟨hp,h₁⟩ := mem_Ioc.mp hp
    obtain ⟨hs,h₂⟩ := mem_Ioc.mp hs
    obtain ⟨v,e₁⟩ := hp'.odd_of_ne_two (by omega)
    obtain ⟨w,e₂⟩ := hs'.odd_of_ne_two (by omega)
    change (p+s,p) ∈ actual t
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Ico.mpr ⟨by dsimp;omega,by dsimp;omega⟩,mem_range.mpr (by dsimp;omega)⟩,?_⟩,?_,?_⟩
    · unfold Mid; dsimp; omega
    · rw [Nat.even_iff]; dsimp; omega
    exact ⟨by dsimp;omega,hp',by simpa using hs'⟩
  intro x _ y _ he
  simp only [Prod.mk.injEq] at he
  apply Prod.ext <;> omega

lemma actual_lower : ∀ᶠ t : ℕ in atTop, (t:ℝ)^2 ≤ 256*(actual t).card*(log t)^2 := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp slice_lower
  filter_upwards [eventually_ge_atTop (4*a),eventually_ge_atTop 64] with t ht ht'
  let v := t/4+1
  have hv : t ≤ 4*v := by unfold v; omega
  have hv' : v ≤ t := by unfold v; omega
  have hp : (1:ℝ) ≤ t := by exact_mod_cast (show 1≤t by omega)
  have hL := log_nonneg hp
  have hs : ((48*v:ℕ):ℝ) ≤ (t:ℝ)^2 := by
    exact_mod_cast (show 48*v ≤ t^2 by nlinarith)
  have hx := log_le_log (by unfold v; positivity) hs
  rw [Real.log_pow,Nat.cast_ofNat] at hx
  have h₁ := ha v (by unfold v; omega)
  have h₂ : (t:ℝ) ≤ 16*(Diagonal.slice v).card * log t := by
    have h₃ : (t:ℝ) ≤ 4*v := by exact_mod_cast hv
    linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) (Diagonal.slice v).card)]
  have h₄ : ((Diagonal.slice v).card:ℝ)^2 ≤ (actual t).card := by exact_mod_cast square ht'
  exact (pow_le_pow_left₀ (by positivity) h₂ 2).trans
    (by linarith [mul_le_mul_of_nonneg_right h₄ (sq_nonneg (log t))])

theorem actual_exceptions (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((missed t).card:ℝ)*(log t)^A ≤ (actual t).card := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [few_missed (A+3),he.eventually_ge_atTop 256,actual_lower] with t h hl ht
  change 256 ≤ log t at hl
  have hp : 0 < log t := by linarith
  rw [pow_add] at h
  apply le_of_mul_le_mul_right _ (show 0 < 256*(log t)^2 by positivity)
  linarith [mul_le_mul_of_nonneg_right hl
    (show 0 ≤ ((missed t).card:ℝ)*(log t)^A*(log t)^2 by positivity)]

end
end Barycenter.Triple
#print axioms Barycenter.Triple.compare_energy
#print axioms Barycenter.Triple.population
#print axioms Barycenter.Triple.few_per_window
#print axioms Barycenter.Triple.pick_three
#print axioms Barycenter.Triple.three_grid
#print axioms Barycenter.Triple.few_missed
#print axioms Barycenter.Triple.simultaneous
#print axioms Barycenter.Triple.near_two
#print axioms Barycenter.Triple.actual_exceptions
