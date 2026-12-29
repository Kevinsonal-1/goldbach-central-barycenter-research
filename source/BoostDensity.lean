import PrimeParents
import RowLog
namespace Barycenter.RowEight.Boost
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


open Sifting Triple LocalFourth Weigh
variable {l y : ℕ} {P : SetN}
def bonus (m l : ℕ) := if l∣m then exp (2/(l:ℝ)) else 1
abbrev chunk (z : ℕ) := z.primesLE \ (16:ℕ).primesLE
def boost (z m : ℕ) := ∏ l∈chunk z,bonus m l

lemma bonus_one (m l : ℕ) : 1 ≤ bonus m l := by
  unfold bonus
  split
  · exact one_le_exp_iff.mpr (by positivity)
  exact le_rfl

lemma boost_one (z m : ℕ) : 1 ≤ boost z m := one_le_prod₀ (fun _ _ => bonus_one _ _)

lemma two_holes (P : SetN) (y : ℕ) (hl : l∣m) : (holes m y P l).card ≤ 2 := by
  have hs : holes m y P l ⊆ {0,y%l} := by
    intro q hq
    have he : m%l=0 := Nat.mod_eq_zero_of_dvd hl
    unfold holes at hq
    split at hq <;> simp [extra,banned,he] at hq ⊢ <;> tauto
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))

lemma exponential_step {x : ℝ} (h : 16 < x) :
    (1-4/x)*exp (2/x) ≤ 1-2/x := by
  have hx : 0 < x := by linarith
  have hf : 0 < 1-4/x := by rw [sub_pos,div_lt_iff₀ hx]; linarith
  have hg : 0 < 1-2/x := by rw [sub_pos,div_lt_iff₀ hx]; linarith
  rw [mul_comm,←le_div_iff₀ hf,←Real.le_log_iff_exp_le (div_pos hg hf)]
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (div_pos hg hf))
  rw [le_sub_comm,inv_div,div_le_iff₀ hg]
  field_simp
  nlinarith

lemma local_gain (m y : ℕ) (P : SetN) (hl : 16 < l) :
    (1-4/(l:ℝ))*bonus m l ≤ 1-((holes m y P l).card:ℝ)/l := by
  by_cases hh : l∣m
  · rw [bonus,ite_eq_left hh]
    refine (exponential_step (by exact_mod_cast hl)).trans ?_
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (by exact_mod_cast two_holes P y hh) (by positivity)) _
  rw [bonus,ite_eq_right hh,mul_one]
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (by exact_mod_cast holes_bound m y P l) (by positivity)) _

theorem density_gain (hc : Clean m y) (hz : 16 ≤ z) (P : SetN) :
    boost z m / (5400*(log z)^4) ≤ (dens (holes m y P) z.primesLE:ℝ) := by
  let L := Nat.primesLE 16
  let U := chunk z
  have sub : L ⊆ z.primesLE := Nat.primesLE_mono hz
  have eq : L ∪ U = z.primesLE := union_sdiff_of_subset sub
  have ok := holes_ok hc P (show pure z.primesLE from fun _ h => (Nat.mem_primesLE.mp h).2)
  have hP := low_density (fun i hi => ok i (sub hi)) (holes_bound m y P)
  have hs (l : ℕ) (h : l ∈ U) := (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2
  have hhi (l : ℕ) (h : l ∈ U) := (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).1
  have hlo (l : ℕ) (h : l ∈ U) : 16 < l := lt_of_not_ge fun hle =>
    (mem_sdiff.mp h).2 (Nat.mem_primesLE.mpr ⟨hle,hs l h⟩)
  have hT := high_density U hz hs hlo hhi
  have hb : 0 ≤ boost z m := zero_le_one.trans (boost_one _ _)
  unfold Sifting.dens
  rw [← eq,prod_union (show Disjoint L U from disjoint_sdiff)]
  push_cast
  rw [show boost z m/(5400*(log z)^4) =
    1/200*(1/(27*(log z)^4)*boost z m) by ring]
  refine mul_le_mul hP ((mul_le_mul_of_nonneg_right hT hb).trans ?_) (by positivity)
    (le_trans (by norm_num) hP)
  unfold boost
  rw [←prod_mul_distrib]
  apply prod_le_prod₀
  · intro i hi
    have h' : (16:ℝ) < i := by exact_mod_cast hlo i hi
    refine mul_nonneg ?_ (zero_le_one.trans (bonus_one _ _))
    rw [sub_nonneg,div_le_iff₀ (by linarith : (0:ℝ) < i)]
    linarith
  exact fun l h => local_gain m y P (hlo l h)

#print axioms two_holes
#print axioms density_gain
end
end Barycenter.RowEight.Boost
