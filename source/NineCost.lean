import NineTest
namespace Barycenter.RowEight.Nine
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {P S T : SetP} {f : Local}

def tested (P : SetP) (D : ℕ) := P.powerset.filter fun S => level S ≤ D
def gain (m : ℕ) (P : SetP) (D : ℕ) := ∑ S∈tested P D,charge m S
def score (m : ℕ) (f : Local) (P : SetP) (D : ℕ) (x : Point) :=
  ∑ S∈tested P D,coefficient m S * wave f S x
def survives (f : Local) (P : SetP) (x : Point) :=
  ∀ p∈P, f p (residue p x) = 1/(p:ℝ)
def spill (N D : ℕ) := (D:ℝ)^3 * rim N (D^2)
variable {D : ℕ}

lemma tested_info (hp : valid P) (hs : S∈tested P D) : valid S ∧ level S ≤ D :=
  ⟨hp.sub (mem_powerset.mp (mem_filter.mp hs).1),(mem_filter.mp hs).2⟩
lemma tested_count (hp : valid P) (D : ℕ) : (tested P D).card ≤ D := by
  have hh : Set.MapsTo level (tested P D) (Icc 1 D) := by
    intro S hs
    have h := tested_info hp hs
    exact mem_Icc.mpr ⟨level_pos h.1,h.2⟩
  have hi : Set.InjOn level (tested P D) := by
    intro S hS T hT he
    rw [← level_factors (tested_info hp hS).1,he,level_factors (tested_info hp hT).1]
  simpa using card_le_card_of_injOn level hh hi

lemma charge_pos (m : ℕ) (S : SetP) : 0 ≤ charge m S :=
  prod_nonneg fun p _ => div_nonneg (cost_bounds _ p).1.le (by positivity)
lemma coef_pos (m : ℕ) (S : SetP) : 0 ≤ coefficient m S := prod_nonneg fun p _ => (cost_bounds _ p).1.le

lemma exact_score (m : ℕ) {x : Point} (h : survives f P x) (D : ℕ) :
    score m f P D x = gain m P D := by
  refine sum_congr rfl fun S hs => ?_
  have hh := mem_powerset.mp (mem_filter.mp hs).1
  rw [coefficient,wave,← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  rw [h i (hh hi),← mul_div_assoc,mul_one]

lemma local_cost (m : ℕ) (hs : valid S) :
    coefficient m S ^ 2 * (∏ p∈S,variance m p) ≤ charge m S := by
  rw [coefficient,← prod_pow,← prod_mul_distrib]
  exact prod_le_prod₀ (fun p hp => mul_nonneg (sq_nonneg _) (variance_bounds m (hs p hp).2).1)
    (fun p hp => (variance_bounds m (hs p hp).2).2.2)

lemma one_pair (hf : Centered m f) (hp : valid P)
    (hs : S∈tested P D) (ht : T∈tested P D) (hD : 1 ≤ D) (hn : D^2 ≤ N) :
    ∑ x∈block N, coefficient m S * wave f S x * (coefficient m T * wave f T x) ≤
      (if S=T then (N:ℝ)^3 * charge m S else 0) + spill N D := by
  obtain ⟨hs',hsD⟩ := tested_info hp hs
  obtain ⟨ht',htD⟩ := tested_info hp ht
  have cs := (coefficient_le m hs').trans (Nat.cast_le.mpr hsD)
  have ct := (coefficient_le m ht').trans (Nat.cast_le.mpr htD)
  have hc := coef_pos m S
  have hd := coef_pos m T
  have hz := rim_pos N (D^2)
  have hu : coefficient m S * coefficient m T ≤ (D:ℝ)^2 :=
    (mul_le_mul cs ct hd (Nat.cast_nonneg _)).trans_eq (sq _).symm
  simp_rw [mul_mul_mul_comm (coefficient m S) _ (coefficient m T),← mul_sum]
  by_cases he : S=T
  · subst T
    simp only [ite_true,← sq]
    have hq := squares hf hs' (hsD.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)) hn
    refine (mul_le_mul_of_nonneg_left hq (sq_nonneg _)).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (local_cost m hs') (by positivity)
    have hl : (S.card:ℝ) ≤ D := by exact_mod_cast (level_card hs').trans hsD
    rw [← mul_assoc,spill,pow_succ (D:ℝ) 2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hc cs _)
      hl (Nat.cast_nonneg _) (by positivity)) hz
  rw [ite_eq_right he, zero_add,spill]
  have hR : level S * level T ≤ D^2 := by rw [sq];exact Nat.mul_le_mul hsD htD
  refine (mul_le_mul_of_nonneg_left (distinct hf hs' ht' he hR hn) (mul_nonneg hc hd)).trans ?_
  exact mul_le_mul_of_nonneg_right (hu.trans (pow_le_pow_right₀
    (by exact_mod_cast hD) (by decide : 2 ≤ 3))) hz

#print axioms one_pair



lemma gain_one (m : ℕ) (P : SetP) (hD : 1 ≤ D) : 1 ≤ gain m P D := by
  have hh : (∅ : SetP) ∈ tested P D := mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),by simpa [level] using hD⟩
  exact (show (1:ℝ)=charge m ∅ by simp [charge]).trans_le
    (single_le_sum (f:=charge m) (fun _ _ => charge_pos m _) hh)

lemma total_cost (hf : Centered m f) (hp : valid P) (hD : 1 ≤ D) (hn : D^2 ≤ N) :
    ∑ x∈block N,(score m f P D x)^2 ≤ (N:ℝ)^3 * gain m P D + 6000*(D:ℝ)^7*N^2 := by
  have hh := sum_le_sum fun S hs => sum_le_sum fun T ht => one_pair hf hp hs ht hD hn
  have he (S : SetP) (hs : S∈tested P D) :
      ∑ T∈tested P D, ((if S=T then (N:ℝ)^3 * charge m S else 0) + spill N D) =
      (N:ℝ)^3 * charge m S + (tested P D).card * spill N D := by
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left hs,sum_const,nsmul_eq_mul]
  simp only [score,sq,sum_mul_sum]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext S
    rw [sum_comm]
  refine hh.trans ?_
  rw [sum_congr rfl he,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,← mul_assoc
    ((tested P D).card:ℝ),← sq]
  refine add_le_add le_rfl ?_
  have ht : ((tested P D).card:ℝ) ≤ D := by exact_mod_cast tested_count hp D
  have hv : 0 ≤ spill N D := mul_nonneg (by positivity) (rim_pos _ _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2) hv).trans_eq ?_
  rw [spill,rim,Nat.cast_pow]
  ring

theorem sieve_count {U : Finset Point} (hf : Centered m f) (hp : valid P)
    (hD : 1 ≤ D) (hn : D^2 ≤ N) (hc : 6000*D^7 ≤ N)
    (hu : U ⊆ block N) (hs : ∀ x∈U,survives f P x) :
    U.card * gain m P D ≤ 2*(N:ℝ)^3 := by
  have hg := gain_one m P hD
  have he : U.card * (gain m P D)^2 ≤ (N:ℝ)^3 * gain m P D + 6000*(D:ℝ)^7*N^2 := by
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _)).trans
      (total_cost hf hp hD hn))
    rw [← nsmul_eq_mul,← sum_const]
    exact le_of_eq (sum_congr rfl fun x hx => by rw [exact_score m (hs x hx)])
  have ht : 6000*(D:ℝ)^7*N^2 ≤ (N:ℝ)^3 := by
    rw [pow_succ' (N:ℝ) 2]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0<gain m P D by linarith)
  linarith only [he,ht,mul_le_mul_of_nonneg_left hg (show (0:ℝ)≤ (N:ℝ)^3 by positivity)]

#print axioms sieve_count

end
end Barycenter.RowEight.Nine
