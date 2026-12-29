import TenTest
import NineCut
namespace Barycenter.RowEight.Ten
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


open Nine (cut cut_le cut_mean cut_sq cut_off)
variable [Fact p.Prime]

def pairCut (n : ℕ) (a : ℤ) {p : ℕ} (v : Vec p) :=
  cut a v + if p∣n then 0 else cut (a+4*n) v

lemma pairCut_le (n : ℕ) (a : ℤ) (v : Vec p) : |pairCut n a v| ≤ width n p := by
  unfold pairCut width
  split
  · rw [add_zero]
    exact cut_le _ _
  exact (abs_add_le _ _).trans ((add_le_add (cut_le _ _) (cut_le _ _)).trans (by norm_num))

lemma pairCut_mean (n : ℕ) (a : ℤ) :
    ∑ x : Vec p,pairCut n a x = 0 := by
  simp only [pairCut,sum_add_distrib,cut_mean,zero_add]
  by_cases h : p∣n <;> simp [h,cut_mean]

lemma apart (hp : 18 ≤ p) (hn : ¬p∣n) (a : ℤ) :
    (a:ZMod p) ≠ ((a+4*n:ℤ):ZMod p) := by
  have hn' : (n:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n p).mp hn
  have h₄ : (4:ZMod p) ≠ 0 := by
    have h : ¬ p∣4 := fun h => by have := Nat.le_of_dvd (by decide) h;omega
    simpa using mt (ZMod.natCast_eq_zero_iff 4 p).mp h
  push_cast
  exact fun h => mul_ne_zero h₄ hn' (add_left_cancel (h.symm.trans (add_zero _).symm))

lemma pairCut_sq (hp : 18 ≤ p) (n : ℕ) (a : ℤ) :
    ∑ x : Vec p,(pairCut n a x)^2 =
      (p:ℝ)^3 * (width n p/(p:ℝ)-(width n p/(p:ℝ))^2) := by
  by_cases hd : p∣n
  · simpa only [pairCut,hd,ite_true,add_zero,width] using cut_sq (p:=p) a
  let u := 2/(p:ℝ)
  have h (x : Vec p) : (pairCut n a x)^2 = (2*u-1)*pairCut n a x + (u-u^2) := by
    simp only [pairCut,ite_eq_right hd,cut,u]
    split_ifs with ha hb
    · exact False.elim (apart hp hd a (ha.symm.trans hb))
    all_goals ring
  simp_rw [h]
  rw [sum_add_distrib,←mul_sum,pairCut_mean,mul_zero,zero_add,sum_const,nsmul_eq_mul,
    card_univ,vec_card,Nat.cast_pow,width,ite_eq_right hd]

lemma pairCut_off (n m : ℕ) (a : ℤ) (i : Label) :
    ∑ x : Vec p,center m i x * pairCut n a x = 0 := by
  by_cases h : p∣n <;> simp [pairCut,h,mul_add,sum_add_distrib,cut_off]

def meter (m : ℕ) (a : ℤ) : Local := fun p x =>
    ((∑ i : Label,center m i x)+pairCut (parent m) a x)/cost m p

lemma crossed (m : ℕ) (a : ℤ) :
    ∑ x : Vec p,(∑ i : Label,center m i x)*pairCut (parent m) a x = 0 := by
  simp_rw [sum_mul]
  rw [sum_comm]
  simp only [pairCut_off,sum_const_zero]

theorem meter_centered (m : ℕ) (a : ℤ) : Centered m (meter m a) := by
  constructor
  · intro p hp _ v
    let _ : Fact p.Prime := ⟨hp⟩
    have hc := (cost_bounds m p).1
    rw [meter,abs_div,abs_of_pos hc,div_le_iff₀ hc]
    have hl := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) fun i _ => center_le m i v)
    refine (abs_add_le _ _).trans ((add_le_add hl (pairCut_le _ a _)).trans ?_)
    rw [sum_const,nsmul_eq_mul,card_univ,label_card]
    unfold cost width
    split_ifs <;> norm_num
  · intro p _ hp
    simp only [meter,← sum_div]
    rw [sum_add_distrib,pairCut_mean,sum_comm]
    simp only [center_mean hp,sum_const_zero,zero_add,zero_div]
  intro p _ hp
  simp only [meter,div_pow,← sum_div,add_sq,sum_add_distrib,mul_assoc (2:ℝ),←mul_sum]
  rw [center_square hp,crossed,pairCut_sq hp,variance,mul_zero,add_zero]
  unfold Barycenter.RowEight.width cost width
  have hp' : 0 < p := by omega
  split_ifs <;> field_simp <;> ring

#print axioms pairCut_sq
#print axioms meter_centered
end
end Barycenter.RowEight.Ten
