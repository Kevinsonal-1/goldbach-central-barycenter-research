-- Partial result for L-goldbach-gn11-central-barycenter.
-- See README.md for sources, assumptions and limitations.
-- Depends on the harmonic analysis and sieve developed in ../barycenter/.
import FourthCross
import ThirdTransfer

-- GridMoment
namespace Barycenter.Frequencies.Grid
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {x y v u : PairNat} {Q N L d a g R z m n : ℕ}
open AnalyticNumberTheory.ExponentialSums

/-- Harmonic moments of the full divisor count. No squarefree hypothesis. -/
def tau (n : ℕ) : ℝ := n.divisors.card
def moment (Q k : ℕ) := ∑ n∈Icc 1 Q,(tau n)^k / n

lemma tau_pos (l : ℕ) : 0 ≤ tau l := Nat.cast_nonneg _
lemma tau_mul (l t : ℕ) : tau (l*t) ≤ tau l * tau t := by
  unfold tau
  rw [Nat.divisors_mul]
  exact_mod_cast Finset.card_mul_le

lemma moment_sq (Q k : ℕ) : moment Q (k+1) ≤ (moment Q k)^2 := by
  let T := Icc 1 Q ×ˢ Icc 1 Q
  let F := fun p : PairNat => (tau p.1)^k/p.1 * ((tau p.2)^k/p.2)
  have hp (p : PairNat) : 0 ≤ F p := by unfold F tau; positivity
  have h (l : ℕ) (hl : l∈Icc 1 Q) : tau l ^ (k+1) / l ≤
      ∑ p∈T, if p.1*p.2=l then F p else 0 := by
    obtain ⟨hl,hq⟩ := mem_Icc.mp hl
    have hf : l.divisorsAntidiagonal ⊆ T.filter (fun p : PairNat => p.1*p.2=l) := by
      intro p ht
      obtain ⟨he,_⟩ := Nat.mem_divisorsAntidiagonal.mp ht
      have hn : 0 < p.1*p.2 := he.symm ▸ hl
      have ha := Nat.pos_of_ne_zero (left_ne_zero_of_mul hn.ne')
      have hb := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn.ne')
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha,?_⟩,mem_Icc.mpr ⟨hb,?_⟩⟩,he⟩
      · exact (Nat.le_of_dvd hl (by rw [← he];exact dvd_mul_right _ _)).trans hq
      exact (Nat.le_of_dvd hl (by rw [← he];exact dvd_mul_left _ _)).trans hq
    rw [← sum_filter]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hf (fun p _ _ => hp p))
    have hh : tau l ^ (k+1) / l = ∑ _p∈l.divisorsAntidiagonal, tau l ^ k / l := by
      rw [Nat.sum_divisorsAntidiagonal (fun _ _ => tau l ^ k / l),sum_const,nsmul_eq_mul,pow_succ]
      unfold tau
      ring
    rw [hh]
    refine sum_le_sum fun p ht => ?_
    have he := (Nat.mem_divisorsAntidiagonal.mp ht).1
    unfold F
    rw [← he,Nat.cast_mul,div_mul_div_comm,← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (tau_pos _) (tau_mul _ _) _) (by positivity)
  refine (sum_le_sum h).trans ?_
  have he : (moment Q k)^2 = ∑ p∈T,F p := by
    unfold T F moment
    rw [sq,sum_mul_sum,sum_product]
  rw [he,sum_comm]
  refine sum_le_sum fun p _ => ?_
  rw [sum_ite_eq]
  split
  · exact le_rfl
  exact hp p

lemma moment_bound (Q k : ℕ) : moment Q k ≤ logs Q ^ (2^k : ℕ) := by
  induction k with
  | zero => simpa only [moment,pow_zero,pow_one] using reciprocal_bound Q
  | succ k ih =>
    rw [pow_succ, pow_mul]
    refine (moment_sq Q k).trans (pow_le_pow_left₀ ?_ ih 2)
    unfold moment tau
    exact sum_nonneg fun _ _ => by positivity

#print axioms moment_bound
end
end Barycenter.Frequencies.Grid

-- GridCosts
namespace Barycenter.Frequencies.Grid
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {x y v u : PairNat} {Q N L d a g R z m n : ℕ}
open AnalyticNumberTheory.ExponentialSums


def lag (z l : ℕ) : ℝ := min (1/(z:ℝ)^2) (1/(l:ℝ))
def bill (z l : ℕ) : ℝ := tau l ^ 4 * lag z l
def fee (Q N z : ℕ) := logs Q * (1/(z:ℝ)^2) * (logs Q)^32 + singleCost Q N * (logs Q)^16

lemma lag_pos (z l : ℕ) : 0 ≤ lag z l := le_min (by positivity) (by positivity)
lemma bill_pos (z l : ℕ) : 0 ≤ bill z l :=
  mul_nonneg (by positivity) (lag_pos z l)

lemma weighted_sq (Q k : ℕ) :
    ∑ x∈pool Q,tau x.1 ^ k * (wt x * wt x) = moment Q k := by
  rw [pool_sum]
  refine sum_congr rfl fun d hd => ?_
  have hh := (mem_Icc.mp hd).1
  simp only [wt,sum_const,card_range,nsmul_eq_mul]
  field_simp

lemma weighted_red (Q k : ℕ) :
    ∑ x∈pool Q,tau x.1 ^ k * (wt x*(1/(red x:ℝ))) ≤ moment Q k ^ 2 := by
  let f := fun x : ℕ × PairNat => (tau x.1 ^ k / x.1) *
    (tau x.2.1 ^ k * (wt x.2 * wt x.2))
  have hi : Function.Injective simpPair :=
    Function.LeftInverse.injective (g:=fun x : ℕ × PairNat => (x.1*x.2.1,x.1*x.2.2)) unsimp
  have he (x : PairNat) (_ : x∈pool Q) :
      tau x.1 ^ k * (wt x*(1/(red x:ℝ))) ≤ f (simpPair x) := by
    have ht : tau x.1 ≤ tau (fact x) * tau (red x) := by
      simpa only [factor] using tau_mul (fact x) (red x)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (tau_pos _) ht k)
      (mul_nonneg (wt_pos x) (by positivity))).trans_eq ?_
    change _ * (1/(x.1:ℝ)*(1/(red x:ℝ))) =
      tau (fact x) ^ k / (fact x:ℝ) * (tau (red x) ^ k * (1/(red x:ℝ)*(1/(red x:ℝ))))
    rw [← factor x,Nat.cast_mul,mul_pow]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  refine (sum_le_sum he).trans ?_
  rw [← sum_image (f:=f) hi.injOn]
  refine (sum_le_sum_of_subset_of_nonneg (simp_image Q)
    (fun i _ _ => by unfold f wt tau;positivity)).trans_eq ?_
  unfold f
  rw [sum_product]
  simp_rw [← mul_sum,weighted_sq]
  rw [← sum_mul,sq]
  rfl

lemma row_cost (hQ : 1 ≤ Q) (N z : ℕ) :
    ∑ x∈pool Q,wt x * bill z x.1 * adj Q N x ≤ fee Q N z := by
  have hp := logs_pos hQ
  have hc := single_pos hQ N
  have h (x : PairNat) (hx : x∈pool Q) :
      wt x * bill z x.1 * adj Q N x ≤
        logs Q * (1/(z:ℝ)^2) * (tau x.1 ^ 4 * (wt x * (1/(red x:ℝ)))) +
        singleCost Q N * (tau x.1 ^ 4 * (wt x * wt x)) := by
    have ht : 0 ≤ logs Q := by linarith
    have hh := wt_pos x
    refine (mul_le_mul_of_nonneg_left ((adj_bound hx N).trans (add_le_add_left
      (diag_row hx) _)) (mul_nonneg hh (bill_pos _ _))).trans ?_
    rw [mul_add,bill]
    refine add_le_add ?_ ?_
    · refine le_trans (b:=wt x*(tau x.1 ^ 4 * (1/(z:ℝ)^2))*(logs Q / (red x:ℝ))) ?_ (le_of_eq (by ring))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) hh) (by positivity)
    refine le_trans (b:=wt x*(tau x.1 ^ 4 * wt x)*singleCost Q N) ?_ (le_of_eq (by ring))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) hh) hc
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,weighted_sq]
  have hm : moment Q 4 ≤ logs Q ^ 16 := moment_bound Q 4
  have hn : 0 ≤ moment Q 4 := sum_nonneg fun _ _ => by positivity
  unfold fee
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_left hm hc)
  refine (weighted_red Q 4).trans ?_
  rw [show 32=16*2 by rfl,pow_mul]
  exact pow_le_pow_left₀ hn hm 2

#print axioms row_cost
end
end Barycenter.Frequencies.Grid

-- GridPair
/- The grouping and image proof adapt FreqGrouped.collect_cells and paired.
   We keep the divisor count at the output frequency instead of a global supremum. -/
namespace Barycenter.Frequencies.Grid
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {x y v u : PairNat} {Q N L d a g R z m n : ℕ}
open AnalyticNumberTheory.ExponentialSums

lemma collect_weighted (R : ℕ) (f : ℕ → ℝ) (hf : ∀ i,0 ≤ f i) :
    (∑ m∈Icc 1 R,∑ n∈Icc 1 R,f (Nat.lcm m n)) ≤ ∑ L∈Icc 1 (R^2),tau L ^ 2 * f L := by
  let S := Icc 1 R ×ˢ Icc 1 R
  have hm (x : PairNat) (hx : x∈S) : jointMod x ∈ Icc 1 (R^2) := by
    obtain ⟨hh,hk⟩ := mem_product.mp hx
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hh
    obtain ⟨h₃,h₄⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨Nat.lcm_pos h₁ h₃,(Nat.le_of_dvd (Nat.mul_pos h₁ h₃)
      (Nat.lcm_dvd_mul _ _)).trans (by rw [sq];exact Nat.mul_le_mul h₂ h₄)⟩
  rw [← show ∑ p∈S,f (jointMod p) = ∑ m∈Icc 1 R,∑ n∈Icc 1 R,f (Nat.lcm m n) by rw [show S = Icc 1 R ×ˢ Icc 1 R from rfl,sum_product];rfl,
      ← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun L hL => ?_
  let T := S.filter fun p => jointMod p=L
  have h₀ : L ≠ 0 := (show 0<L from (mem_Icc.mp hL).1).ne'
  have hs : T ⊆ L.divisors ×ˢ L.divisors := by
    intro x hx
    have h := (mem_filter.mp hx).2
    rw [← h]
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_left _ _,by rwa [h]⟩,
      Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_right _ _,by rwa [h]⟩⟩
  have ht : (T.card:ℝ) ≤ tau L ^ 2 := by
    have hh := card_le_card hs
    rw [card_product,← sq] at hh
    unfold tau
    exact_mod_cast hh
  rw [sum_congr (g:=fun _ => f L) rfl (fun p hp => congrArg f (mem_filter.mp hp).2),
    sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ht (hf _)


lemma collect_pair (R : ℕ) (f : ℕ → ℂ → ℝ) (hf : ∀ l v,0 ≤ f l v) :
    ∑ x∈pool R,∑ y∈pool R,wt x * wt y * f (Nat.lcm x.1 y.1) (phase x*phase y) ≤
      ∑ p∈pool (R^2),tau p.1 ^ 2 * (wt p * f p.1 (phase p)) := by
  simp_rw [pool_sum]
  let g := fun d : ℕ => ∑ h∈range d,wt (d,h) * f d (phase (d,h))
  have he (d : ℕ) : ∑ h∈range d,tau d ^ 2 * (wt (d,h) * f d (phase (d,h))) =
      tau d ^ 2 * g d := (mul_sum _ _ _).symm
  simp_rw [he]
  refine le_trans ?_ (collect_weighted R g (fun d => sum_nonneg fun i _ =>
    mul_nonneg (wt_pos _) (hf _ _)))
  refine le_of_eq (sum_congr rfl fun m hm => ?_)
  rw [sum_comm]
  exact sum_congr rfl fun n hn => cell (mem_Icc.mp hm).1 (mem_Icc.mp hn).1 (f (Nat.lcm m n))

#print axioms collect_pair
end
end Barycenter.Frequencies.Grid

-- GridEnergy
namespace Barycenter.Frequencies.Grid
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {x y v u : PairNat} {Q N L d a g R z m n : ℕ}
open AnalyticNumberTheory.ExponentialSums

def pay (N z : ℕ) (x y : PairNat) := wt x * bill z x.1 * (wt y * full N x y)
def edgeK (N z l : ℕ) (w : ℂ) (k : ℕ) (v : ℂ) :=
  min (lag z l) (lag z k) * ‖kernel N (w*v)‖

lemma edgeK_pos (N z l : ℕ) (w : ℂ) (k : ℕ) (v : ℂ) : 0 ≤ edgeK N z l w k v :=
  mul_nonneg (le_min (lag_pos _ _) (lag_pos _ _)) (norm_nonneg _)

lemma balance (z l k : ℕ) :
    tau l ^ 2 * tau k ^ 2 * min (lag z l) (lag z k) ≤ bill z l + bill z k := by
  have ht : tau l ^ 2 * tau k ^ 2 ≤ tau l ^ 4 + tau k ^ 4 := by
    nlinarith only [sq_nonneg (tau l ^ 2 - tau k ^ 2),mul_nonneg (sq_nonneg (tau l)) (sq_nonneg (tau k))]
  refine (mul_le_mul_of_nonneg_right ht (le_min (lag_pos _ _) (lag_pos _ _))).trans ?_
  rw [add_mul,bill,bill]
  exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))

lemma account (hx : x∈pool Q) (hy : y∈pool Q) (N z : ℕ) :
    tau x.1 ^ 2 * (wt x * (tau y.1 ^ 2 * (wt y * edgeK N z x.1 (phase x) y.1 (phase y)))) ≤
      pay N z x y + pay N z y x := by
  have he : full N y x = full N x y := by
    simp only [full,res_swap y x,diff_symm N y x]
  have hh := mul_le_mul (balance z x.1 y.1) (kernel_edge hx hy N) (norm_nonneg _)
    (add_nonneg (bill_pos _ _) (bill_pos _ _))
  have hc := mul_le_mul_of_nonneg_left hh (mul_nonneg (wt_pos x) (wt_pos y))
  unfold pay edgeK
  rw [he]
  linarith only [hc]

lemma edgeK_cost (hQ : 1 ≤ Q) (N z : ℕ) :
    ∑ x∈pool Q, tau x.1 ^ 2 * (wt x * ∑ y∈pool Q,
      tau y.1 ^ 2 * (wt y * edgeK N z x.1 (phase x) y.1 (phase y))) ≤ 2 * fee Q N z := by
  have he : ∑ x∈pool Q,∑ y∈pool Q,pay N z x y ≤ fee Q N z := by
    simp only [pay,← mul_sum]
    exact row_cost hQ N z
  have hh : ∑ x∈pool Q,∑ y∈pool Q,pay N z y x ≤ fee Q N z := by rw [sum_comm]; exact he
  simp only [mul_sum]
  refine (sum_le_sum (fun x hx => sum_le_sum (fun y hy => account hx hy N z))).trans ?_
  simp only [sum_add_distrib]
  exact (add_le_add he hh).trans_eq (two_mul _).symm

def quadFee (N z : ℕ) (x y v u : PairNat) := wt x * wt y * (wt v * wt u *
    edgeK N z (Nat.lcm x.1 y.1) (phase x*phase y) (Nat.lcm v.1 u.1) (phase v*phase u))

lemma quadFee_pos (N z : ℕ) (x y v u : PairNat) : 0 ≤ quadFee N z x y v u :=
  mul_nonneg (mul_nonneg (wt_pos _) (wt_pos _))
    (mul_nonneg (mul_nonneg (wt_pos _) (wt_pos _)) (edgeK_pos _ _ _ _ _ _))

theorem energy (hR : 1 ≤ R) (N z : ℕ) :
    ∑ x∈pool R,∑ y∈pool R,∑ v∈pool R,∑ u∈pool R,quadFee N z x y v u ≤
      2 * fee (R^2) N z := by
  let F := fun (l : ℕ) (w : ℂ) => ∑ v∈pool R,∑ u∈pool R,wt v * wt u *
      edgeK N z l w (Nat.lcm v.1 u.1) (phase v*phase u)
  have hp (l : ℕ) (w : ℂ) : 0 ≤ F l w := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (wt_pos _) (wt_pos _)) (edgeK_pos _ _ _ _ _ _)
  simp only [quadFee,← mul_sum]
  refine (collect_pair R F hp).trans (le_trans ?_ (edgeK_cost (one_le_pow₀ hR) N z))
  exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (collect_pair R (edgeK N z p.1 (phase p)) (edgeK_pos _ _ _ _))
      (wt_pos _)) (sq_nonneg _)

#print axioms energy
end
end Barycenter.Frequencies.Grid

-- GridRatio
namespace Barycenter.Frequencies.Grid
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {x y v u : PairNat} {Q N L d a g R z m n : ℕ}
open AnalyticNumberTheory.ExponentialSums


def leastAt (x y v u : PairNat) : Prop := u.1 ≤ x.1 ∧ u.1 ≤ y.1 ∧ u.1 ≤ v.1
def faceK (N : ℕ) (x y v u : PairNat) :=
  ‖kernel N (phase x*phase y*(phase v*phase u))‖

lemma faceK_pos (N : ℕ) (x y v u : PairNat) : 0 ≤ faceK N x y v u := norm_nonneg _
lemma faceK_le (N : ℕ) (x y v u : PairNat) : faceK N x y v u ≤ 1 := by
  apply kernel_unit
  simp only [norm_mul,phase_unit,one_mul]

lemma smaller_wt (hu : u∈pool R) (hx : u.1 ≤ x.1) : wt x ≤ wt u := by
  have ht := (in_pool.mp hu).1
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hx)

lemma product_lag (hz : 1 ≤ z) (hx : z ≤ x.1) (hy : z ≤ y.1) :
    wt x * wt y ≤ lag z (Nat.lcm x.1 y.1) := by
  have hh := hz.trans hx
  have ht := hz.trans hy
  have hp := Nat.lcm_pos hh ht
  have hq := Nat.le_of_dvd (Nat.mul_pos hh ht) (Nat.lcm_dvd_mul x.1 y.1)
  rw [wt,wt,div_mul_div_comm,one_mul]
  exact le_min (one_div_le_one_div_of_le (by positivity)
    (by rw [sq];exact_mod_cast Nat.mul_le_mul hx hy))
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hq))

lemma face_ratio (hz : 1 ≤ z) (hu : u∈pool R)
    (hx : z ≤ x.1) (hy : z ≤ y.1) (hv : z ≤ v.1) (hzu : z ≤ u.1)
    (hf : leastAt x y v u) :
    (wt x * wt y * wt v)^2 ≤ wt x * wt y * (wt v * wt u *
       min (lag z (Nat.lcm x.1 y.1)) (lag z (Nat.lcm v.1 u.1))) := by
  obtain ⟨ha,hb,hc⟩ := hf
  have h₁ := smaller_wt hu ha
  have h₂ := smaller_wt hu hb
  have h₃ := smaller_wt hu hc
  have p₁ := wt_pos x
  have p₂ := wt_pos y
  have p₃ := wt_pos v
  have p₄ := wt_pos u
  have h : wt x * wt y * wt v ≤ wt u *
      min (lag z (Nat.lcm x.1 y.1)) (lag z (Nat.lcm v.1 u.1)) := by
    rw [mul_min_of_nonneg _ _ p₄]
    refine le_min ?_ ?_
    · rw [mul_comm (wt x * wt y)]
      exact mul_le_mul h₃ (product_lag hz hx hy) (by positivity) p₄
    refine le_trans (b:=wt u*(wt v*wt u)) ?_ (mul_le_mul_of_nonneg_left
      (product_lag hz hv hzu) p₄)
    rw [mul_left_comm (wt u),mul_comm (wt v)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ p₂ p₄) p₃
  rw [sq]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

def pickK (N : ℕ) (x y v u : PairNat) :=
  if leastAt x y v u then faceK N x y v u else 0

lemma pickK_pos (N : ℕ) (x y v u : PairNat) : 0 ≤ pickK N x y v u := by
  unfold pickK
  split
  · exact faceK_pos _ _ _ _ _
  exact le_rfl

lemma selected (hz : 1 ≤ z) (hu : u∈pool R)
    (hx : z ≤ x.1) (hy : z ≤ y.1) (hv : z ≤ v.1) (hzu : z ≤ u.1) (N : ℕ) :
    (wt x * wt y * wt v)^2 * (pickK N x y v u)^2 ≤ quadFee N z x y v u := by
  unfold pickK
  split
  next hf =>
    have hh := faceK_le N x y v u
    have ht : faceK N x y v u ^ 2 ≤ faceK N x y v u := by
      rw [sq]
      exact mul_le_of_le_one_right (faceK_pos _ _ _ _ _) hh
    refine (mul_le_mul (face_ratio hz hu hx hy hv hzu hf) ht (sq_nonneg _)
      ((sq_nonneg _).trans (face_ratio hz hu hx hy hv hzu hf))).trans_eq ?_
    unfold quadFee edgeK faceK
    ring
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
  exact quadFee_pos _ _ _ _ _ _

#print axioms selected
end
end Barycenter.Frequencies.Grid

-- GridFace
namespace Barycenter.Frequencies.Grid
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {x y v u : PairNat} {Q N L d a g R z m n : ℕ}
open AnalyticNumberTheory.ExponentialSums

variable {S : Finset PairNat}
def remainK (N : ℕ) (S : Finset PairNat) (x y v : PairNat) :=
  ∑ u∈S, (pickK N x y v u)^2

lemma remainK_pos (N : ℕ) (S : Finset PairNat) (x y v : PairNat) :
    0 ≤ remainK N S x y v := sum_nonneg fun _ _ => sq_nonneg _

lemma remainK_le (hu : u∈S) (N : ℕ) (x y v : PairNat) :
    (pickK N x y v u)^2 ≤ remainK N S x y v :=
  single_le_sum (f:=fun t => (pickK N x y v t)^2) (fun _ _ => sq_nonneg _) hu

lemma widen4 (hs : S ⊆ pool R) (f : PairNat → PairNat → PairNat → PairNat → ℝ)
    (hf : ∀ i j k l, 0 ≤ f i j k l) :
    ∑ x∈S,∑ y∈S,∑ v∈S,∑ u∈S, f x y v u ≤
      ∑ x∈pool R,∑ y∈pool R,∑ v∈pool R,∑ u∈pool R, f x y v u := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hf _ _ _ _))
  refine sum_le_sum fun _ _ => ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => hf _ _ _ _))
  refine sum_le_sum fun _ _ => ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
    sum_nonneg fun _ _ => hf _ _ _ _))
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hf _ _ _ _)

theorem face_bound (hR : 1 ≤ R) (hz : 1 ≤ z) (hs : S ⊆ pool R)
    (hss : ∀ x∈S,z ≤ x.1) (N : ℕ) :
    ∑ x∈S,∑ y∈S,∑ v∈S,(wt x * wt y * wt v)^2 * remainK N S x y v ≤
      2 * fee (R^2) N z := by
  simp only [remainK,mul_sum]
  refine le_trans ?_ ((widen4 hs (quadFee N z) (quadFee_pos N z)).trans (energy hR N z))
  exact sum_le_sum fun x hx => sum_le_sum fun y hy => sum_le_sum fun v hv => sum_le_sum fun u hu =>
    selected hz (hs hu) (hss x hx) (hss y hy) (hss v hv) (hss u hu) N

#print axioms face_bound
end
end Barycenter.Frequencies.Grid

-- GridReduced
namespace Barycenter.Frequencies.Grid
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {x y v u : PairNat} {Q N L d a g R z m n : ℕ}
open AnalyticNumberTheory.ExponentialSums


def reduced (R z : ℕ) := (pool R).filter fun x => z ≤ x.1 ∧ x.1.Coprime x.2

lemma reduced_sub (R z : ℕ) : reduced R z ⊆ pool R := filter_subset _ _
lemma reduced_large (hx : x∈reduced R z) : z ≤ x.1 := (mem_filter.mp hx).2.1
lemma reduced_primitive (hx : x∈reduced R z) : IsPrimitiveRoot (phase x) x.1 := by
  have ha := (in_pool.mp (reduced_sub R z hx)).1
  have hp := (primitive_phase ha).pow_of_coprime x.2 ((mem_filter.mp hx).2.2.symm)
  rwa [basic_phase,Prod.mk.eta] at hp

lemma phase_inj : Set.InjOn phase (reduced R z) := by
  intro x hx y hy he
  have hx' := reduced_primitive hx
  have hy' := reduced_primitive hy
  have h : x.1 = y.1 := Nat.dvd_antisymm
    (hx'.dvd_of_pow_eq_one _ (by rw [he];exact hy'.pow_eq_one))
    (hy'.dvd_of_pow_eq_one _ (by rw [← he];exact hx'.pow_eq_one))
  have ha := in_pool.mp (reduced_sub R z hx)
  have hb := in_pool.mp (reduced_sub R z hy)
  refine Prod.ext h ((primitive_phase ha.1).pow_inj ha.2.2 (h.symm ▸ hb.2.2) ?_)
  rw [basic_phase,basic_phase,h]
  exact (show phase (y.1,x.2) = phase x by rw [← h]).trans he

lemma opposite (hx : x∈pool R) :
    ∃ a∈pool R, phase a * phase x = 1 := by
  obtain ⟨ha,hb,hc⟩ := in_pool.mp hx
  rcases Nat.eq_zero_or_pos x.2 with hd|hd
  · exact ⟨x,hx,by simp [phase,hd,e_zero]⟩
  refine ⟨(x.1,x.1-x.2),in_pool.mpr ⟨ha,hb,by dsimp;omega⟩,?_⟩
  simp only [phase,← e_add,← add_div,Nat.cast_sub hc.le,sub_add_cancel]
  rw [div_self (by positivity : (x.1:ℝ) ≠ 0)]
  simpa using e_natCast 1

lemma smaller (hx : x∈pool R) (hz : z ≤ red x) : (simpPair x).2∈reduced R z :=
  mem_filter.mpr ⟨(mem_product.mp (simp_image R (mem_image_of_mem simpPair hx))).2,
    hz,Nat.coprime_div_gcd_div_gcd (fact_pos hx)⟩

lemma reduce_phase (hx : x∈pool R) : phase (simpPair x).2 = phase x := by
  have hg := fact_pos hx
  have he : (fact x:ℝ) ≠ 0 := by positivity
  change e (((x.2/fact x:ℕ):ℝ) / ((x.1/fact x:ℕ):ℝ)) = _
  rw [Nat.cast_div (show fact x ∣ x.2 from Nat.gcd_dvd_right _ _) he,
      Nat.cast_div (show fact x ∣ x.1 from Nat.gcd_dvd_left _ _) he,div_div_div_cancel_right₀ he]
  rfl

#print axioms phase_inj
#print axioms reduce_phase
end
end Barycenter.Frequencies.Grid

-- GridShift
namespace Barycenter.Frequencies.Grid
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {x y v u : PairNat} {Q N L d a g R z m n : ℕ}
open AnalyticNumberTheory.ExponentialSums

/- Shifted version of FreqKernel.kernel_near. -/
lemma near_shift (hx : x∈pool Q) (hy : y∈pool Q) (he : res x y ≠ 0) {w : ℂ} (hw : ‖w‖=1)
    (hc : ‖1-phase x*phase y‖ ≤ 2 * ‖1-w*phase y‖) (N : ℕ) :
    ‖kernel N (w*phase y)‖ ≤ diff N x y := by
  have ha := (in_pool.mp hx).1
  have hb := (in_pool.mp hy).1
  have hd : 0 < den x y := Nat.mul_pos ha hb
  have hf := (gap_info false hx hy he).1
  have ht := (gap_info true hx hy he).1
  let g := min (gap false x y) (gap true x y)
  let a := (num x y:ℝ)/den x y
  have hg : 0 < g := lt_min hf ht
  have hdist : distToInt a = (g:ℝ)/den x y := distToInt_div_natCast _ _
  have hp : 0 < distToInt a := hdist.symm ▸ (by positivity : 0 < (g:ℝ)/den x y)
  rw [phase_mul ha hb] at hc
  have hs : 4*distToInt a ≤ 2*‖1-w*phase y‖ :=
    (four_mul_distToInt_le_norm_one_sub_e a).trans hc
  have hn : w*phase y ≠ 1 := by
    intro heq
    rw [heq,sub_self,norm_zero] at hs
    linarith
  rw [diff,ite_eq_right he]
  refine (kernel_point (by rw [norm_mul,hw,phase_unit,one_mul]) hn N).trans ?_
  have hh : 2/‖1-w*phase y‖ ≤ 1/distToInt a := by
    rw [div_le_div_iff₀ (by linarith) hp]
    linarith
  refine (div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)).trans ?_
  rw [hdist,show 1/((g:ℝ)/den x y)/N = (den x y:ℝ)/N*(1/(g:ℝ)) by field_simp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold g
  rw [Nat.cast_min]
  rcases le_total (gap false x y:ℝ) (gap true x y:ℝ) with h|h
  · rw [min_eq_left h];exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_right h];exact le_add_of_nonneg_left (by positivity)


def toll (R N : ℕ) := 1 + (R:ℝ) * singleCost R N

lemma toll_pos (hr : 1 ≤ R) (N : ℕ) : 0 ≤ toll R N :=
  add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (single_pos hr N))

lemma best_tone (hr : 1 ≤ R) (w : ℂ) :
    ∃ x∈pool R, ∀ y∈pool R, ‖1-phase x*phase y‖ ≤ 2 * ‖1-w*phase y‖ := by
  obtain ⟨x,hx,h⟩ := (pool R).exists_min_image (fun p => ‖phase p-w‖)
    ⟨(1,0),in_pool.mpr ⟨le_rfl,hr,by decide⟩⟩
  refine ⟨x,hx,fun y hy => ?_⟩
  obtain ⟨v,hv,he⟩ := opposite hy
  have ht := h v hv
  have hh : ‖phase v-w‖ = ‖1-w*phase y‖ := by
    rw [← mul_one ‖phase v-w‖,← phase_unit y,← norm_mul,sub_mul,he]
  have hu := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) (w * phase y) (phase x * phase y)
  rw [← sub_mul,norm_mul,phase_unit,mul_one,norm_sub_rev w (phase x)] at hu
  linarith

#print axioms near_shift
end
end Barycenter.Frequencies.Grid

-- GridRows
namespace Barycenter.Frequencies.Grid
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {x y v u : PairNat} {Q N L d a g R z m n : ℕ}
open AnalyticNumberTheory.ExponentialSums

lemma unique_tone (hx : x∈pool R) (z : ℕ) :
    ∑ y∈reduced R z, (if res x y=0 then (1:ℝ) else 0) ≤ 1 := by
  let S := (reduced R z).filter fun y => res x y=0
  have hh : S.card ≤ 1 := by
    refine card_le_one.mpr fun y hy v hv => ?_
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    have hn : phase x ≠ 0 := by
      intro h
      have hp := phase_unit x
      simp [h] at hp
    exact phase_inj hy hv (mul_left_cancel₀ hn
      ((collision hx (reduced_sub R z hy) hy').trans
       (collision hx (reduced_sub R z hv) hv').symm))
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hh

theorem shifted_row (hr : 1 ≤ R) (N z : ℕ) {w : ℂ} (hw : ‖w‖=1) :
    ∑ y∈reduced R z, ‖kernel N (w*phase y)‖ ≤ toll R N := by
  obtain ⟨x,hx,h⟩ := best_tone hr w
  have he (y : PairNat) (hy : y∈reduced R z) :
      ‖kernel N (w*phase y)‖ ≤ (if res x y=0 then (1:ℝ) else 0) +
        (R:ℝ) * (wt y * diff N x y) := by
    have hy' := reduced_sub R z hy
    by_cases hs : res x y=0
    · rw [ite_eq_left hs]
      exact (kernel_unit (by rw [norm_mul,hw,phase_unit,one_mul]) N).trans
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (wt_pos _) (diff_pos _ _ _))))
    rw [ite_eq_right hs,zero_add,← mul_assoc]
    refine (near_shift hx hy' hs hw (h y hy') N).trans ?_
    have ha := (in_pool.mp hy').1
    have hb := (in_pool.mp hy').2.1
    apply le_mul_of_one_le_left (diff_pos _ _ _)
    rw [wt,← mul_div_assoc,mul_one]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < y.1)).mpr (by rw [one_mul];exact_mod_cast hb)
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add (unique_tone hx z) (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (reduced_sub R z) (fun _ _ _ =>
      mul_nonneg (wt_pos _) (diff_pos _ _ _))).trans (off_row hx N)) (Nat.cast_nonneg _))

lemma face_row (hr : 1 ≤ R) (N z : ℕ) (x y v : PairNat) :
    ∑ u∈reduced R z, faceK N x y v u ≤ toll R N := by
  simp only [faceK,← mul_assoc]
  exact shifted_row hr N z (by simp only [norm_mul,phase_unit,one_mul])

lemma reduced_square (R z : ℕ) :
    ∑ x∈reduced R z, (wt x)^2 ≤ logs R := by
  refine (sum_le_sum_of_subset_of_nonneg (reduced_sub R z) (fun _ _ _ => sq_nonneg _)).trans ?_
  simpa only [sq,pow_zero,one_mul,moment] using
    (weighted_sq R 0).trans_le (show moment R 0 ≤ logs R by simpa using moment_bound R 0)

#print axioms shifted_row
#print axioms face_row
end
end Barycenter.Frequencies.Grid

-- GridProduct
namespace Barycenter.Frequencies.Grid
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {x y v u : PairNat} {Q N L d a g R z m n : ℕ}
open AnalyticNumberTheory.ExponentialSums


abbrev Side := PairNat × PairNat × PairNat × PairNat
def sides (R z : ℕ) := reduced R z ×ˢ reduced R z ×ˢ reduced R z ×ˢ reduced R z

def arm (N : ℕ) (p q : Side) :=
  faceK N p.1 p.2.1 p.2.2.1 q.1 * faceK N p.1 p.2.2.1 p.2.2.2 q.2.1
def link (N : ℕ) (p q : Side) := arm N p q * arm N q p
def sideWt (p : Side) := wt p.1 * (wt p.2.1 * wt p.2.2.1 * wt p.2.2.2)
def chosen (N : ℕ) (p q : Side) := pickK N p.2.1 p.2.2.1 p.2.2.2 q.2.2.2
def remain (R N z : ℕ) (p : Side) :=
  remainK N (reduced R z) p.2.1 p.2.2.1 p.2.2.2

lemma arm_pos (N : ℕ) (p q : Side) : 0 ≤ arm N p q :=
  mul_nonneg (faceK_pos _ _ _ _ _) (faceK_pos _ _ _ _ _)
lemma link_pos (N : ℕ) (p q : Side) : 0 ≤ link N p q :=
  mul_nonneg (arm_pos _ _ _) (arm_pos _ _ _)
lemma sideWt_pos (p : Side) : 0 ≤ sideWt p :=
  mul_nonneg (wt_pos _) (mul_nonneg (mul_nonneg (wt_pos _) (wt_pos _)) (wt_pos _))
lemma chosen_pos (N : ℕ) (p q : Side) : 0 ≤ chosen N p q := pickK_pos _ _ _ _ _
lemma remain_pos (R N z : ℕ) (p : Side) : 0 ≤ remain R N z p := remainK_pos _ _ _ _ _

lemma side_sum (R z : ℕ) (f : Side → ℝ) :
    ∑ p∈sides R z,f p = ∑ d∈reduced R z,∑ b∈reduced R z,∑ x∈reduced R z,
      ∑ c∈reduced R z,f (d,b,x,c) := by
  simp only [sides,sum_product]

lemma arm_sum (hr : 1 ≤ R) (N z : ℕ) (v u : PairNat) (p : Side) :
    ∑ w∈reduced R z,∑ a∈reduced R z,arm N (v,u,w,a) p ≤ (toll R N)^2 := by
  have hs (w : PairNat) (_ : w∈reduced R z) :
      ∑ a∈reduced R z,arm N (v,u,w,a) p ≤ faceK N v u p.1 w * toll R N := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (face_row hr N z v w p.2.1) (faceK_pos _ _ _ _ _))
    rw [mul_sum]
    refine le_of_eq (sum_congr rfl fun a _ => ?_)
    simp only [arm,faceK,mul_comm (phase w) (phase p.1),mul_comm (phase a) (phase p.2.1)]
  refine (sum_le_sum hs).trans ?_
  rw [← sum_mul,sq]
  exact mul_le_mul_of_nonneg_right (face_row hr N z v u p.1) (toll_pos hr N)

lemma link_row (hr : 1 ≤ R) (N z : ℕ) (p : Side) :
    ∑ q∈sides R z,link N p q ≤ (toll R N)^4 := by
  rw [side_sum]
  let f := fun v : PairNat => faceK N p.1 p.2.1 p.2.2.1 v
  let g := fun u : PairNat => faceK N p.1 p.2.2.1 p.2.2.2 u
  have hh (v u : PairNat) :
      ∑ w∈reduced R z,∑ a∈reduced R z,link N p (v,u,w,a) ≤ f v * g u * (toll R N)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (arm_sum hr N z v u p)
      (mul_nonneg (faceK_pos _ _ _ _ _) (faceK_pos _ _ _ _ _)))
    simp only [link,arm,← mul_sum,f,g]
    exact le_rfl
  refine (sum_le_sum fun v _ => sum_le_sum fun u _ => hh v u).trans ?_
  simp only [← sum_mul,← mul_sum]
  rw [show (toll R N)^4 = (toll R N*toll R N)*(toll R N)^2 by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (face_row hr N z _ _ _) (face_row hr N z _ _ _)
    (sum_nonneg fun _ _ => faceK_pos _ _ _ _ _) (toll_pos hr N)) (sq_nonneg _)

lemma link_col (hr : 1 ≤ R) (N z : ℕ) (q : Side) :
    ∑ p∈sides R z,link N p q ≤ (toll R N)^4 := by
  simpa only [link,mul_comm (arm N q _) (arm N _ q)] using link_row hr N z q

#print axioms link_row
#print axioms link_col
end
end Barycenter.Frequencies.Grid

-- GridCorner
namespace Barycenter.Frequencies.Grid
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {x y v u : PairNat} {Q N L d a g R z m n : ℕ}
open AnalyticNumberTheory.ExponentialSums


lemma side_square (R z : ℕ) : ∑ p∈sides R z, (sideWt p)^2 ≤ logs R ^ 4 := by
  have he : ∑ p∈sides R z, (sideWt p)^2 =
      (∑ x∈reduced R z,(wt x)^2)^4 := by
    rw [side_sum]
    simp only [sideWt,mul_pow,← mul_sum,← sum_mul]
    ring
  rw [he]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) (reduced_square _ _) _

lemma remaining_fee (hr : 1 ≤ R) (hz : 1 ≤ z) (N : ℕ) :
    ∑ p∈sides R z,(sideWt p)^2 * remain R N z p ≤ logs R * (2 * fee (R^2) N z) := by
  rw [side_sum]
  have he (d b x c : PairNat) : (sideWt (d,b,x,c))^2 * remain R N z (d,b,x,c) =
      (wt d)^2 * ((wt b * wt x * wt c)^2 * remainK N (reduced R z) b x c) := by
    simp only [sideWt,remain,mul_pow,mul_assoc]
  simp_rw [he,← mul_sum]
  rw [← sum_mul]
  exact mul_le_mul (reduced_square R z)
    (face_bound hr hz (reduced_sub _ _) (fun _ h => reduced_large h) N)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (remainK_pos _ _ _ _ _)) (zero_le_one.trans (logs_pos hr))

def leftBill (N : ℕ) (p q : Side) := sideWt p ^ 2 * chosen N p q ^ 2 * link N p q
def rightBill (N : ℕ) (p q : Side) := sideWt q ^ 2 * link N p q
def packet (N : ℕ) (p q : Side) := sideWt p * sideWt q * chosen N p q * link N p q

lemma packet_pos (N : ℕ) (p q : Side) : 0 ≤ packet N p q :=
  mul_nonneg (mul_nonneg (mul_nonneg (sideWt_pos _) (sideWt_pos _)) (chosen_pos _ _ _))
    (link_pos _ _ _)

lemma left_total (hr : 1 ≤ R) (hz : 1 ≤ z) (N : ℕ) :
    ∑ p∈sides R z,∑ q∈sides R z,leftBill N p q ≤
      logs R * (2 * fee (R^2) N z) * toll R N ^ 4 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (remaining_fee hr hz N) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun p _ => le_trans ?_ (mul_le_mul_of_nonneg_left (link_row hr N z p)
    (mul_nonneg (sq_nonneg _) (remain_pos _ _ _ _)))
  rw [mul_sum]
  refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (link_pos _ _ _)
  have hq' := (mem_product.mp (mem_product.mp (mem_product.mp hq).2).2).2
  exact remainK_le hq' N _ _ _

lemma right_total (hr : 1 ≤ R) (N z : ℕ) :
    ∑ p∈sides R z,∑ q∈sides R z,rightBill N p q ≤ logs R ^ 4 * toll R N ^ 4 := by
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (side_square R z) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun q _ => ?_
  unfold rightBill
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (link_col hr N z q) (sq_nonneg _)

def balanceCost (R N z : ℕ) :=
  (logs R * (2 * fee (R^2) N z) * toll R N ^ 4) * (logs R ^ 4 * toll R N ^ 4)

lemma packet_cs (R N z : ℕ) :
    (∑ p∈sides R z,∑ q∈sides R z,packet N p q)^2 ≤
       (∑ p∈sides R z,∑ q∈sides R z,leftBill N p q) *
       (∑ p∈sides R z,∑ q∈sides R z,rightBill N p q) := by
  let f := fun r : Side × Side => sideWt r.1 * chosen N r.1 r.2 * √(link N r.1 r.2)
  let g := fun r : Side × Side => sideWt r.2 * √(link N r.1 r.2)
  have hh := sum_mul_sq_le_sq_mul_sq (sides R z ×ˢ sides R z) f g
  have he (p q : Side) : f (p,q)*g (p,q) = packet N p q := by
    unfold f g packet
    dsimp only
    rw [mul_mul_mul_comm,← sq, Real.sq_sqrt (link_pos _ _ _)]
    ring
  have hf (p q : Side) : f (p,q)^2 = leftBill N p q := by
    simp only [f,mul_pow,Real.sq_sqrt (link_pos _ _ _),leftBill]
  have hg (p q : Side) : g (p,q)^2 = rightBill N p q := by
    simp only [g,mul_pow,Real.sq_sqrt (link_pos _ _ _),rightBill]
  simpa only [sum_product,he,hf,hg] using hh

theorem packet_bound (hr : 1 ≤ R) (hz : 1 ≤ z) (N : ℕ) :
    ∑ p∈sides R z,∑ q∈sides R z,packet N p q ≤ √(balanceCost R N z) := by
  refine le_sqrt_of_sq_le ((packet_cs R N z).trans ?_)
  exact mul_le_mul (left_total hr hz N) (right_total hr N z)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (link_pos _ _ _))
    ((sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (link_pos _ _ _)).trans (left_total hr hz N))

#print axioms packet_bound
end
end Barycenter.Frequencies.Grid

-- GridRotation
namespace Barycenter.Frequencies.Grid
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {x y v u : PairNat} {Q N L d a g R z m n : ℕ}
open AnalyticNumberTheory.ExponentialSums

abbrev Turn := Bool × Bool

def mask (r : Turn) : Vertex := vertices false r.1 r.2
def flip (r : Turn) : Vertex ≃ Vertex where
  toFun v i := xor (v i) (mask r i)
  invFun v i := xor (v i) (mask r i)
  left_inv := by intro v;funext i;dsimp only;cases v i <;> cases mask r i <;> rfl
  right_inv := by intro v;funext i;dsimp only;cases v i <;> cases mask r i <;> rfl

def swapFace (r : Turn) : Coord ≃ Coord where
  toFun c := (c.1, xor c.2 (mask r c.1))
  invFun c := (c.1, xor c.2 (mask r c.1))
  left_inv := by rintro ⟨i,b⟩;dsimp only;cases b <;> cases mask r i <;> rfl
  right_inv := by rintro ⟨i,b⟩;dsimp only;cases b <;> cases mask r i <;> rfl

def twin (A : Spectrum) : Side × Side :=
  ((A (vertices true false false), A (vertices false true false),
    A (vertices false false false), A (vertices false false true)),
   (A (vertices true true false), A (vertices true false true),
    A (vertices true true true), A (vertices false true true)))

def reordered (r : Turn) (A : Spectrum) := twin (A ∘ flip r)
def support8 (R z : ℕ) : Finset Spectrum := Fintype.piFinset fun _ => reduced R z

lemma flip_face (r : Turn) (A : Spectrum) (c : Coord) :
    face (A ∘ flip r) c = face A (swapFace r c) := by
  rw [face,face]
  conv_rhs => rw [← Equiv.prod_comp (flip r)]
  refine prod_congr rfl fun v _ => ?_
  have hh : flip r v (swapFace r c).1 = (swapFace r c).2 ↔ v c.1=c.2 := by
    change xor (v c.1) (mask r c.1) = xor c.2 (mask r c.1) ↔ _
    cases v c.1 <;> cases c.2 <;> cases mask r c.1 <;> decide
  simp only [Function.comp_apply,hh]

lemma flip_profile (r : Turn) (A : Spectrum) (N : ℕ) :
    profile N (A ∘ flip r) = profile N A := by
  simp only [profile,flip_face]
  exact Equiv.prod_comp (swapFace r) (fun c => kernel N (face A c))

lemma flip_wt (r : Turn) (A : Spectrum) : spectrumWt (A ∘ flip r) = spectrumWt A :=
  Equiv.prod_comp (flip r) (fun v => wt (A v))

lemma reordered_inj (r : Turn) : Function.Injective (reordered r) := by
  intro A B h
  unfold reordered at h
  have he : A ∘ flip r = B ∘ flip r := by
    generalize A ∘ flip r = X, B ∘ flip r = Y at *
    funext v
    have hv : vertices (v 0) (v 1) (v 2)=v := by funext i;fin_cases i <;> rfl
    rw [← hv]
    simp only [twin,Prod.mk.injEq] at h
    cases (v 0) <;> cases (v 1) <;> cases (v 2) <;> tauto
  funext v
  obtain ⟨u,rfl⟩ := (flip r).surjective v
  exact congrFun he u

lemma reorder_subset (r : Turn) (R z : ℕ) :
    (support8 R z).image (reordered r) ⊆ sides R z ×ˢ sides R z := by
  intro v hv
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hv
  have hh : ∀ v,A v ∈ reduced R z := Fintype.mem_piFinset.mp hA
  simp [reordered,twin,sides,hh]

def admits (p : Side × Side) :=
  leastAt p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.2.2.2

lemma flip_at (r : Turn) (b c : Bool) : flip r (vertices false b c) =
    vertices false (xor b r.1) (xor c r.2) := by
  funext i
  fin_cases i <;> rfl

lemma admit_exists (A : Spectrum) : ∃ r : Turn, admits (reordered r A) := by
  let f := fun r : Turn => (A (flip r (vertices false true true))).1
  obtain ⟨⟨i,j⟩,_,h⟩ := univ.exists_min_image f univ_nonempty
  have h₁ := h (i,!j) (mem_univ _)
  have h₂ := h (!i,!j) (mem_univ _)
  have h₃ := h (!i,j) (mem_univ _)
  refine ⟨(i,j),?_⟩
  simp only [f,admits,reordered,twin,Function.comp_apply,leastAt,flip_at] at h₁ h₂ h₃ ⊢
  cases i <;> cases j <;> exact ⟨h₁,h₂,h₃⟩

#print axioms admit_exists
#print axioms flip_profile
end
end Barycenter.Frequencies.Grid

-- GridCube
namespace Barycenter.Frequencies.Grid
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {x y v u : PairNat} {Q N L d a g R z m n : ℕ}
open AnalyticNumberTheory.ExponentialSums


section
lemma test0 (i j k : Bool) : vertices i j k 0 = i := rfl
lemma test1 (i j k : Bool) : vertices i j k 1 = j := rfl
lemma test2 (i j k : Bool) : vertices i j k 2 = k := rfl

lemma exact_profile (A : Spectrum) (N : ℕ) (h : admits (twin A)) :
    spectrumWt A * ‖profile N A‖ =
      packet N (twin A).1 (twin A).2 * ‖kernel N (face A (2,true))‖ := by
  have ht : chosen N (twin A).1 (twin A).2 =
      faceK N (A (vertices false true false)) (A (vertices false false false))
        (A (vertices false false true)) (A (vertices false true true)) := by
    unfold chosen pickK
    unfold admits at h
    rw [ite_eq_left h]
    rfl
  have h0 : ‖kernel N (face A (0,false))‖ =
      faceK N (A (vertices false true false))
        (A (vertices false false false))
        (A (vertices false false true))
        (A (vertices false true true)) := by
    unfold faceK
    apply congrArg (fun w => ‖kernel N w‖)
    simp only [face,corners,test0,ite_true,ite_false,mul_one,reduceCtorEq]
    ac_rfl
  have h1 : ‖kernel N (face A (0,true))‖ =
      faceK N (A (vertices true true false))
        (A (vertices true false true))
        (A (vertices true true true))
        (A (vertices true false false)) := by
    unfold faceK
    apply congrArg (fun w => ‖kernel N w‖)
    simp only [face,corners,test0,ite_true,ite_false,one_mul,reduceCtorEq]
    ac_rfl
  have h2 : ‖kernel N (face A (1,false))‖ =
      faceK N (A (vertices true false false))
        (A (vertices false false false))
        (A (vertices false false true))
        (A (vertices true false true)) := by
    unfold faceK
    apply congrArg (fun w => ‖kernel N w‖)
    simp only [face,corners,test1,ite_true,ite_false,mul_one,reduceCtorEq]
    ac_rfl
  have h3 : ‖kernel N (face A (1,true))‖ =
      faceK N (A (vertices true true false))
        (A (vertices true true true))
        (A (vertices false true true))
        (A (vertices false true false)) := by
    unfold faceK
    apply congrArg (fun w => ‖kernel N w‖)
    simp only [face,corners,test1,ite_true,ite_false,mul_one,one_mul,reduceCtorEq]
    ac_rfl
  have h4 : ‖kernel N (face A (2,false))‖ =
      faceK N (A (vertices true false false))
        (A (vertices false true false))
        (A (vertices false false false))
        (A (vertices true true false)) := by
    unfold faceK
    apply congrArg (fun w => ‖kernel N w‖)
    simp only [face,corners,test2,ite_true,ite_false,mul_one,reduceCtorEq]
    ac_rfl
  rw [packet,ht,spectrumWt,corners,profile,norm_prod,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool,Fin.prod_univ_three,link,arm,sideWt,twin,h0,h1,h2,h3,h4]
  ring

end

def term (N : ℕ) (t : Side × Side) := packet N t.1 t.2
lemma term_pos (N : ℕ) (t : Side × Side) : 0 ≤ term N t := packet_pos _ _ _

lemma turn_le (A : Spectrum) (N : ℕ) :
    spectrumWt A * ‖profile N A‖ ≤ ∑ r : Turn,term N (reordered r A) := by
  obtain ⟨r,hr⟩ := admit_exists A
  refine le_trans ?_ (single_le_sum (f:=fun j => term N (reordered j A))
    (fun _ _ => term_pos _ _) (mem_univ r))
  rw [← flip_wt r A,← flip_profile r A,exact_profile _ N hr]
  exact mul_le_of_le_one_right (packet_pos _ _ _) (kernel_unit (face_unit _ _) _)

lemma reorder_bound (hr : 1 ≤ R) (hz : 1 ≤ z) (N : ℕ) (r : Turn) :
    ∑ A∈support8 R z,term N (reordered r A) ≤ √(balanceCost R N z) := by
  rw [← sum_image (f:=term N) (reordered_inj r).injOn]
  refine (sum_le_sum_of_subset_of_nonneg (reorder_subset r R z) (fun _ _ _ => term_pos _ _)).trans ?_
  rw [sum_product]
  exact packet_bound hr hz N

theorem main_profile (hr : 1 ≤ R) (hz : 1 ≤ z) (N : ℕ) :
    ∑ A∈support8 R z,spectrumWt A * ‖profile N A‖ ≤ 4 * √(balanceCost R N z) := by
  refine (sum_le_sum (fun A _ => turn_le A N)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun r _ => reorder_bound hr hz N r).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  norm_num [Turn]

#print axioms exact_profile
#print axioms main_profile
end
end Barycenter.Frequencies.Grid

-- GridMerge
namespace Barycenter.Frequencies.Grid
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {x y v u : PairNat} {Q N L d a g R z m n : ℕ}
open AnalyticNumberTheory.ExponentialSums

def merge (R : ℕ) (f : PairNat → ℂ) (x : PairNat) : ℂ :=
  ∑ y∈(pool R).filter (fun y => (simpPair y).2=x),f y

lemma merge_bound {f : PairNat → ℂ} {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ x∈pool R, ‖f x‖ ≤ C*wt x) (x : PairNat) :
    ‖merge R f x‖ ≤ C * logs R * wt x := by
  let S := (pool R).filter (fun y => (simpPair y).2=x)
  have hi : Set.InjOn fact S := by
    intro u hu v hv he
    have hh : simpPair u = simpPair v :=
      Prod.ext he ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
    exact (unsimp u).symm.trans (by rw [hh,unsimp])
  have hs : S.image fact ⊆ Icc 1 R := by
    intro i ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact (mem_product.mp (simp_image R
      (mem_image_of_mem simpPair (mem_filter.mp hy).1))).1
  have he (y : PairNat) (hy : y∈S) : wt y = (1/(fact y:ℝ))*wt x := by
    rw [← (mem_filter.mp hy).2]
    change 1/(y.1:ℝ) = (1/(fact y:ℝ))*(1/(red y:ℝ))
    rw [← factor y,Nat.cast_mul,div_mul_div_comm,one_mul]
  unfold merge
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun y h => hf y (mem_filter.mp h).1)).trans ?_)
  rw [← mul_sum,sum_congr rfl he,← sum_mul,← sum_image (f:=fun i : ℕ => 1/(i:ℝ)) hi,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    (reciprocal_bound R)) (wt_pos _)) hc

lemma merge_support {f : PairNat → ℂ}
    (hf : ∀ x∈pool R,f x≠0 → z ≤ red x) (x : PairNat) (hx : x∉reduced R z) :
    merge R f x = 0 := by
  refine sum_eq_zero fun y hy => ?_
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  by_contra hn
  exact hx (he ▸ smaller hy (hf _ hy hn))

lemma merge_exact (R : ℕ) (f : PairNat → ℂ) : spectral R (merge R f) = spectral R f := by
  funext n
  have hs (x : PairNat) (hx : x∈pool R) : (simpPair x).2 ∈ pool R :=
    (mem_product.mp (simp_image R (mem_image_of_mem simpPair hx))).2
  unfold spectral
  conv_rhs => rw [← sum_fiberwise_of_maps_to hs]
  refine sum_congr rfl fun x _ => ?_
  rw [merge,sum_mul]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  rw [← he,reduce_phase hy]

#print axioms merge_bound
#print axioms merge_exact
end
end Barycenter.Frequencies.Grid

-- GridAverage
namespace Barycenter.Frequencies.Grid
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {x y v u : PairNat} {Q N L d a g R z m n : ℕ}
open AnalyticNumberTheory.ExponentialSums

variable {f : PairNat → ℂ} {C : ℝ}

lemma narrow (hs : ∀ x, x∉reduced R z → f x=0) (N : ℕ) :
    avgCube N (spectral R f) = ∑ A∈support8 R z,coeff f A*profile N A := by
  rw [avg_expansion]
  have hh : support8 R z ⊆ octet R := fun A hA =>
    octet_mem.mpr fun v => reduced_sub _ _ (Fintype.mem_piFinset.mp hA v)
  refine (sum_subset hh ?_).symm
  intro A _ hA
  have he : ¬∀ v,A v∈reduced R z := fun h => hA (Fintype.mem_piFinset.mpr h)
  push Not at he
  obtain ⟨v,hv⟩ := he
  rw [coeff,prod_eq_zero (mem_univ v) (hs _ hv),zero_mul]

lemma small_spectrum (hr : 1 ≤ R) (hz : 1 ≤ z) (N : ℕ)
    (hs : ∀ x,x∉reduced R z → f x=0) (hf : ∀ x∈pool R, ‖f x‖ ≤ C*wt x) :
    ‖avgCube N (spectral R f)‖ ≤ C^8 * (4*√(balanceCost R N z)) := by
  rw [narrow hs]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (main_profile hr hz N) (by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun A hA => ?_
  rw [norm_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [coeff,norm_prod]
  have hh := prod_le_prod₀ (s:=univ) (fun _ _ => norm_nonneg _)
    (fun v _ => hf _ (reduced_sub _ _ (Fintype.mem_piFinset.mp hA v)))
  rwa [prod_mul_distrib,prod_const,card_univ,v_card] at hh

theorem spectrum_bound (hr : 1 ≤ R) (hz : 1 ≤ z) (N : ℕ) (hc : 0 ≤ C)
    (hs : ∀ x∈pool R, f x≠0 → z ≤ red x) (hf : ∀ x∈pool R, ‖f x‖ ≤ C*wt x) :
    ‖avgCube N (spectral R f)‖ ≤ (C*logs R)^8 * (4*√(balanceCost R N z)) := by
  rw [← merge_exact R f]
  exact small_spectrum hr hz N (merge_support hs) (fun x _ => merge_bound hc hf x)

theorem average {S : Finset (Finset ℕ)} {B D : Finset ℕ → ℕ}
    (h : nice R z S B D) (hz : 1 ≤ z) (hr : 1 ≤ R) (N : ℕ) {c : Finset ℕ → ℝ}
    (hc : ∀ T∈S, |c T| ≤ C) (H : ℕ) :
    |cubeMass N (sieveFn S B D c H)|/(N:ℝ)^6 ≤
      (C*logs R)^8 * (4*√(balanceCost R N z)) := by
  rw [← norm_expansion h]
  have hC : 0 ≤ |C| := abs_nonneg _
  have ht (T : Finset ℕ) (hT : T∈S) := (hc T hT).trans (le_abs_self C)
  have he := spectrum_bound hr hz N hC (fun x hx => harmonics_red (c:=c) (H:=H) h hx)
    (fun x _ => harmonics_bound h hC ht H x)
  rwa [mul_pow,Even.pow_abs (by decide : Even 8),← mul_pow] at he

#print axioms spectrum_bound
#print axioms average
end
end Barycenter.Frequencies.Grid

-- GridNumeric
namespace Barycenter.Frequencies.Grid
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {x y v u : PairNat} {Q N L d a g R z m n : ℕ}
open AnalyticNumberTheory.ExponentialSums

lemma plain_log (hr : 16 ≤ R) : 1 ≤ log R :=
  (Real.le_log_iff_exp_le (by positivity)).mpr (Real.exp_one_lt_d9.le.trans
    (le_trans (by norm_num) (show (16:ℝ) ≤ R by exact_mod_cast hr)))

lemma log01 (hr : 16 ≤ R) : logs R ≤ 2*log R := by
  unfold logs
  linarith [plain_log hr]
lemma log02 (hr : 16 ≤ R) : logs (R^2) ≤ 3*log R := by
  rw [logs,Nat.cast_pow,log_pow]
  push_cast
  linarith [plain_log hr]
lemma log04 (hr : 16 ≤ R) : logs ((R^2)^2) ≤ 5*log R := by
  rw [logs,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow]
  push_cast
  linarith [plain_log hr]

lemma toll_bound (hr : 16 ≤ R) (hz : 0 < z) (hs : z^2 * R^2 ≤ N) :
    toll R N ≤ 13 * log R := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hs
  have ht : (R:ℝ)^2 ≤ N := by
    exact_mod_cast (Nat.le_trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < z^2)) hs)
  have hp := plain_log hr
  have hq : 0 ≤ log R := by linarith
  have hv : 4*(R:ℝ)^2*logs (R^2) ≤ 12*log R*N := by
    refine le_trans (b:=4*(N:ℝ)*(3*log R)) ?_ (le_of_eq (by ring))
    exact mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) (log02 hr)
      (zero_le_one.trans (logs_pos (one_le_pow₀ (by omega : 1 ≤ R)))) (by positivity)
  unfold toll singleCost
  have hh : (R:ℝ)*(4*R*logs (R^2)/N) ≤ 12*log R := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    rw [show (R:ℝ)*(4*R*logs (R^2)) = 4*(R:ℝ)^2*logs (R^2) by ring]
    exact hv
  linarith

lemma single_bound (hr : 16 ≤ R) (hz : 0 < z) (hs : z^2 * R^2 ≤ N) :
    singleCost (R^2) N ≤ 20 * log R / (z:ℝ)^2 := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hs
  have ht : (z:ℝ)^2*(R:ℝ)^2 ≤ N := by exact_mod_cast hs
  have hp := plain_log hr
  have hq : 0 ≤ log R := by linarith
  rw [singleCost,Nat.cast_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 20*log R))
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (log04 hr)
    (by positivity : 0 ≤ 4*(R:ℝ)^2)) (sq_nonneg (z:ℝ))) ?_
  exact le_of_eq (by ring)

#print axioms single_bound
end
end Barycenter.Frequencies.Grid

-- GridBudget
namespace Barycenter.Frequencies.Grid
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {x y v u : PairNat} {Q N L d a g R z m n : ℕ}
open AnalyticNumberTheory.ExponentialSums


lemma fee_bound (hr : 16 ≤ R) (hz : 0 < z) (hs : z^2*R^2 ≤ N) :
    fee (R^2) N z ≤ 2^60 * (log R)^33 / (z:ℝ)^2 := by
  have h0 := plain_log hr
  have hq : 0 ≤ log R := zero_le_one.trans h0
  have hq' : 0 ≤ logs (R^2) :=
    zero_le_one.trans (logs_pos (one_le_pow₀ (by omega : 1 ≤ R)))
  have h₁ : logs (R^2) * (1/(z:ℝ)^2) * logs (R^2) ^ 32 ≤
      (3:ℝ)^33 * (log R)^33 / (z:ℝ)^2 := by
    refine le_trans (b:=3*log R * (1/(z:ℝ)^2) * (3*log R)^32) ?_ (le_of_eq (by ring))
    gcongr <;> exact log02 hr
  have h₂ : singleCost (R^2) N * logs (R^2) ^ 16 ≤
      20 * (3:ℝ)^16 * (log R)^33 / (z:ℝ)^2 := by
    refine le_trans (b:=20*log R/(z:ℝ)^2 * (3*log R)^16) ?_ ?_
    · exact mul_le_mul (single_bound hr hz hs)
        (pow_le_pow_left₀ hq' (log02 hr) _) (by positivity) (by positivity)
    rw [show 20*log R/(z:ℝ)^2 * (3*log R)^16 =
      20*(3:ℝ)^16 * (log R)^17/(z:ℝ)^2 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h0 (by decide : 17 ≤ 33)) (by positivity)) (by positivity)
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_div,← add_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by norm_num : (3:ℝ)^33+20*(3:ℝ)^16 ≤ 2^60) (by positivity)) (by positivity)

lemma balance_bound (hr : 16 ≤ R) (hz : 0 < z) (hs : z^2*R^2 ≤ N) :
    √(balanceCost R N z) ≤ 2^48 * (log R)^23 / (z:ℝ) := by
  have hp := plain_log hr
  have hn : 0 ≤ log R := by linarith
  have hr' : 1 ≤ R := by omega
  have ht := toll_pos hr' N
  have hl := zero_le_one.trans (logs_pos hr')
  have hq := zero_le_one.trans (logs_pos (one_le_pow₀ (n:=2) hr'))
  have hf : 0 ≤ fee (R^2) N z := by
    have hk := single_pos (one_le_pow₀ (n:=2) hr') N
    unfold fee
    positivity
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  unfold balanceCost
  refine le_trans (b:= (2*log R * (2 * (2^60*(log R)^33/(z:ℝ)^2)) * (13*log R)^4)
    * ((2*log R)^4*(13*log R)^4)) ?_ ?_
  · have h₀ := pow_le_pow_left₀ hl (log01 hr) 4
    have h₁ := pow_le_pow_left₀ ht (toll_bound hr hz hs) 4
    have h₂ := mul_le_mul_of_nonneg_left (fee_bound hr hz hs) (by norm_num : (0:ℝ) ≤ 2)
    have h₃ := mul_le_mul (log01 hr) h₂ (by positivity) (by positivity)
    have h₄ := mul_le_mul h₃ h₁ (by positivity) (by positivity)
    have h₅ := mul_le_mul h₀ h₁ (by positivity) (by positivity)
    exact mul_le_mul h₄ h₅ (by positivity) (by positivity)
  rw [show (2*log R * (2 * (2^60*(log R)^33/(z:ℝ)^2)) * (13*log R)^4)
    * ((2*log R)^4*(13*log R)^4) = (2^66*13^8)*(log R)^46/(z:ℝ)^2 by ring,
    show (2^48*(log R)^23/(z:ℝ))^2 = 2^96*(log R)^46/(z:ℝ)^2 by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by norm_num : (2:ℝ)^66*13^8 ≤ 2^96) (by positivity)) (by positivity)

#print axioms balance_bound
end
end Barycenter.Frequencies.Grid

-- GridSieve
namespace Barycenter.Frequencies.Grid
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {x y v u : PairNat} {Q N L d a g R z m n : ℕ}
open AnalyticNumberTheory.ExponentialSums


theorem square_range {S : Finset (Finset ℕ)} {B D : Finset ℕ → ℕ}
    (h : nice R z S B D) (hz : 0 < z) (hr : 16 ≤ R) (hs : z^2*R^2 ≤ N)
    {c : Finset ℕ → ℝ} {C : ℝ} (hc : ∀ T∈S, |c T| ≤ C) (H : ℕ) :
    |cubeMass N (sieveFn S B D c H)|/(N:ℝ)^6 ≤
      C^8 * (2^58 * (log R)^31 / (z:ℝ)) := by
  have hr' : 1 ≤ R := by omega
  have hl := zero_le_one.trans (logs_pos hr')
  have hp := zero_le_one.trans (plain_log hr)
  refine (average h hz hr' N hc H).trans ?_
  rw [mul_pow,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (b:=(2*log R)^8 * (4*(2^48*(log R)^23 / (z:ℝ)))) ?_ (le_of_eq (by ring))
  exact mul_le_mul (pow_le_pow_left₀ hl (log01 hr) _)
    (mul_le_mul_of_nonneg_left (balance_bound hr hz hs) (by norm_num))
    (by positivity) (by positivity)

lemma fit_budget (hr : 16 ≤ R) (z : ℕ) :
    2^58 * (log R)^31 / (z:ℝ) ≤ (256/z)*(Real.exp 4352*(log R)^256) := by
  have he : (2:ℝ)^58 ≤ Real.exp 4352 := by
    have hp : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    refine (pow_le_pow_left₀ (by norm_num) hp 58).trans ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by norm_num)
  have hl := plain_log hr
  have hh : 0 ≤ log R := by linarith
  rw [show (256/(z:ℝ))*(Real.exp 4352*(log R)^256) =
      (256 * Real.exp 4352) * (log R)^256 / (z:ℝ) by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul (he.trans
    (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))) (pow_le_pow_right₀ hl (by decide))
    (by positivity) (by positivity)) (by positivity)

#print axioms square_range
#print axioms fit_budget
end
end Barycenter.Frequencies.Grid

-- GridThird
namespace Barycenter.Frequencies.Grid
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {x y v u : PairNat} {Q N L d a g R z m n : ℕ}
open AnalyticNumberTheory.ExponentialSums


open Barycenter.Five

theorem range3 (R : ℕ) : Range3 R := by
  intro S z N B D h hz hr hs c hc H
  have hu := square_range h hz hr hs hc H
  rw [one_pow,one_mul] at hu
  exact hu.trans (fit_budget hr z)

theorem input3 : Input3 := Eventually.of_forall range3

theorem combined3 (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((exceptions3 t).card:ℝ)*(log t)^A ≤ (actual t).card ∧
    ((exceptions3 t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 ∧
    (∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉exceptions3 t →
      ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
        ((2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*p+2*e+2*j-6)%3) →
          Accepted3 t (2*n+2*e) (4*p+2*e+2*j-6)) ∧
    (∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉exceptions3 t →
      ∀ e : ℕ, e ≤ 1 → ∃ y, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*n+2*e)%3=y%3 ∧ Accepted3 t (2*n+2*e) y) :=
  (relative3 input3 A).and ((few_exceptions3 input3 A).and (every_shift3.and within_two3))

#print axioms input3
#print axioms combined3
end
end Barycenter.Frequencies.Grid
