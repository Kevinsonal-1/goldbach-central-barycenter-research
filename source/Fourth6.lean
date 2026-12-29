-- Three genuine primes and a fourth with at most six prime factors counted with multiplicity.
-- Partial result. Compile Fourth7 first.
import Fourth7

-- LadderCut
namespace Barycenter.Ladder
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {z b k R E a t u w m y : ℕ} {P T S U : SetN} {F : Finset (ℕ × ℕ)}

def GoodBase (b : ℕ) : Prop := 1000 ≤ b ∧ From b ∧ 1000 ≤ log b
lemma recip_sum {l z : ℕ} (h : GoodBase b) (hb : b ≤ l) (hl : l ≤ z)
    (hs : Triple.pure T) (low : ∀ p∈T,l ≤ p) (hi : ∀ p∈T,p ≤ z) :
    ∑ p∈T,1/(p:ℝ) ≤ c₀*(1/1000+log (log z)-log (log l)) := by
  have hbl : (b:ℝ) ≤ l := by exact_mod_cast hb
  have h₀ := h.1
  have h₁ : (1:ℝ) < l := by exact_mod_cast (show 1<l by omega)
  have h₂ : (l:ℝ) ≤ z := by exact_mod_cast hl
  have h₃ (p : ℕ) (hp : p∈T) : (p:ℝ) ≤ z := by exact_mod_cast hi p hp
  have hh := abel T (fun x hx => h.2.1 x (hbl.trans hx)) h₁ h₂ hs
    (fun i h => by exact_mod_cast low i h) h₃
  have ht := theta_bound T (h.2.1 z (hbl.trans h₂)) hs h₃
  have hp := Real.log_pos (h₁.trans_le h₂)
  have hr := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
    (mul_nonneg (Nat.cast_nonneg z) hp.le)
  have hw := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1000)
    (h.2.2.trans (Real.log_le_log (by positivity) hbl))
  unfold allowance c₀ at hh
  unfold c₀ at hr ⊢
  linarith

lemma cut_sum {l : ℕ} (h : GoodBase b) (hb : b ≤ l) (hl : l ≤ z)
    (hs : Triple.pure T) (low : ∀ p∈T,l ≤ p) (hi : ∀ p∈T,p ≤ z)
    (hk : 4 ≤ k) (hh : z^k ≤ l^(k+1)) :
    ∑ p∈T,1/(p:ℝ) ≤ c₀*(1/1000+log (((k:ℝ)+1)/k)) := by
  have h₀ := h.1
  have h₁ : (1:ℝ)<l := by exact_mod_cast (show 1<l by omega)
  have h₂ := Real.log_pos h₁
  have h₃ := Real.log_pos (h₁.trans_le (by exact_mod_cast hl : (l:ℝ)≤z))
  have hz : 0 < z := by omega
  have he := Real.log_le_log (by positivity : 0 < (z:ℝ)^k)
    (by exact_mod_cast hh : (z:ℝ)^k ≤ (l:ℝ)^(k+1))
  rw [Real.log_pow,Real.log_pow,Nat.cast_add,Nat.cast_one] at he
  have hh' : log z ≤ ((k:ℝ)+1)/k*log l := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact he
  have ht := Real.log_le_log h₃ hh'
  rw [Real.log_mul (by positivity) h₂.ne'] at ht
  refine (recip_sum h hb hl hs low hi).trans (mul_le_mul_of_nonneg_left ?_ (by unfold c₀;norm_num))
  linarith

lemma log_control {x : ℝ} (h : 0 < x) (h' : x ≤ 5/4) :
    201/200*(c₀*(1/1000+log x)) ≤ log (100/99*x) := by
  have hx := Real.log_le_sub_one_of_pos h
  have hu := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 99/100)
  rw [show (99:ℝ)/100=(100/99:ℝ)⁻¹ by norm_num,Real.log_inv] at hu
  rw [Real.log_mul (by norm_num) h.ne']
  unfold c₀
  linarith

lemma density_cut (h : GoodBase b) (hs : Triple.pure T) (low : ∀ p∈T,b < p)
    (hi : ∀ p∈T,p ≤ z) (hk : 4 ≤ k) (hh : ∀ p∈T,z^k < p^(k+1)) :
    1 ≤ (100/99*(((k:ℝ)+1)/k)) * localDensity T := by
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hr : 1 ≤ ((k:ℝ)+1)/k := by rw [le_div_iff₀ (by positivity)];linarith
  by_cases hn : T.Nonempty
  · let l := T.min' hn
    have hl : l∈T := min'_mem T hn
    have hsum := cut_sum h (low _ hl).le (hi _ hl) hs (fun p hp => min'_le _ _ hp) hi hk (hh _ hl).le
    have hlog := log_control (by linarith : 0 < ((k:ℝ)+1)/k)
      (by rw [div_le_iff₀ (by positivity)];linarith)
    have he (p : ℕ) (hp : p∈T) :
        1 ≤ Real.exp (201/200*(1/(p:ℝ))) * (1-(p:ℝ)⁻¹) := by
      have ht : (1000:ℝ) < p := by exact_mod_cast h.1.trans_lt (low p hp)
      have hp' : 0 < (p:ℝ) := by linarith
      have hh' : 0 ≤ 1-(p:ℝ)⁻¹ := by rw [sub_nonneg,← one_div,div_le_iff₀ hp'];linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hh')
      field_simp
      linarith
    have hv := one_le_prod₀ he
    rw [prod_mul_distrib,← Real.exp_sum,← mul_sum] at hv
    refine hv.trans (mul_le_mul_of_nonneg_right ?_ (real_density T))
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp]
    exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans hlog
  rw [not_nonempty_iff_eq_empty.mp hn,show localDensity ∅ = 1 from prod_empty,mul_one]
  linarith

end
end Barycenter.Ladder

-- LadderStep
namespace Barycenter.Ladder
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {z b k R E a t u w m y : ℕ} {P T S U : SetN} {F : Finset (ℕ × ℕ)}

def eps (j : ℕ) : ℝ := if j ≤ 4 then 1 else 14/25*(1/2)^(j-5)
lemma eps_pos (j : ℕ) : 0 ≤ eps j := by unfold eps;split <;> positivity

lemma recurrence (hk : 5 ≤ k) :
    100/99*(((k:ℝ)+1)/k)*(eps (k+1)+eps (k-1)) ≤ eps k+eps (k-1) := by
  by_cases he : k=5
  · subst k;norm_num [eps]
  have hh : (6:ℝ) ≤ k := by exact_mod_cast (by omega : 6 ≤ k)
  have hl : 100/99*(((k:ℝ)+1)/k) ≤ 6/5 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have ha : eps (k+1)=eps k*(1/2) := by
    unfold eps
    rw [ite_eq_right (by omega : ¬ k+1 ≤ 4),ite_eq_right (by omega : ¬ k ≤ 4),
      show k+1-5=k-5+1 by omega,pow_succ,mul_assoc]
  have hb : eps k=eps (k-1)*(1/2) := by
    unfold eps
    rw [ite_eq_right (by omega : ¬ k ≤ 4),ite_eq_right (by omega : ¬ k-1 ≤ 4),
      show k-5=k-1-5+1 by omega,pow_succ,mul_assoc]
  exact (mul_le_mul_of_nonneg_right hl (add_nonneg (eps_pos _) (eps_pos _))).trans (by linarith)

variable (X Y : Mass)
def Budget (X Y : Mass) (E : ℕ) (S U : SetN) (k : ℕ) :=
  Weigh.err X Y S U ≤ remain X Y E S U + eps k * Y.val S U

lemma collect {k : ℕ} (h : Budget X Y E P U (k+1))
    (dis : Disjoint P T)
    (hstep : ∀ l∈T, ∀ V ⊆ P∪T, l∉V → Budget X Y E V (insert l U) (k-1)) :
    Weigh.err X Y (P∪T) U + eps (k-1)*Y.val (P∪T) U ≤
      remain X Y E (P∪T) U + (eps (k+1)+eps (k-1))*Y.val P U := by
  induction T using Finset.induction_on with
  | empty =>
    rw [union_empty]
    unfold Budget at h
    linarith
  | @insert l T hl ih =>
    have sub : P ∪ T ⊆ P∪insert l T := union_subset_union (Subset.refl _) (subset_insert _ _)
    have hn : l∉P∪T := fun hh => (mem_union.mp hh).elim
      (fun hp => disjoint_left.mp dis hp (mem_insert_self _ _)) hl
    have h₁ := ih (dis.mono_right (subset_insert _ _))
      (fun p hp V hv => hstep p (mem_insert_of_mem hp) V (hv.trans sub))
    have h₂ := hstep l (mem_insert_self _ _) (P∪T) sub hn
    unfold Budget at h₂
    rw [union_insert,rem_insert X Y hn,Y.split _ _ _ hn]
    linarith only [h₁,h₂,err_insert X Y (U:=U) hn]

lemma next_step (hk : 5 ≤ k) (h : Budget X Y E P U (k+1))
    (hy : Y.val P U ≤ 100/99*(((k:ℝ)+1)/k)*Y.val (P∪T) U)
    (dis : Disjoint P T)
    (hstep : ∀ l∈T, ∀ V ⊆ P∪T, l∉V → Budget X Y E V (insert l U) (k-1)) :
    Budget X Y E (P∪T) U k := by
  have hh := collect X Y h dis hstep
  have ha := mul_le_mul_of_nonneg_right (recurrence hk) (Y.pos (P∪T) U)
  have hb := mul_le_mul_of_nonneg_left hy (add_nonneg (eps_pos (k+1)) (eps_pos (k-1)))
  unfold Budget
  linarith only [hh,ha,hb]

lemma initial (h : Budget X Y E P U 5)
    (hy : Y.val P U ≤ 100/99*((4+1)/4)*Y.val (P∪T) U) :
    Budget X Y E (P∪T) U 4 := by
  have he := X.mono (show P ⊆ P∪T from subset_union_left) U
  have hr := rem_mono X Y (D:=E) (show P ⊆ P∪T from subset_union_left) U
  unfold Budget Weigh.err at h ⊢
  norm_num [eps,abs_le] at h ⊢
  constructor
  · linarith [X.pos (P∪T) U,rem_pos X Y E (P∪T) U]
  linarith [Y.pos (P∪T) U]

end
end Barycenter.Ladder

-- LadderCompare
namespace Barycenter.Ladder
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {z b k R E a t u w m y : ℕ} {P T S U : SetN} {F : Finset (ℕ × ℕ)}

lemma model_ratio (X : Mass) (hd : Disjoint P T) (hu : Disjoint (P∪T) U) {c : ℝ}
    (hc : 1 ≤ c * localDensity T) :
    (productM X).val P U ≤ c * (productM X).val (P∪T) U := by
  have he : Disjoint P U := hu.mono_left subset_union_left
  have hh : localDensity (P∪T) = localDensity P * localDensity T := prod_union hd
  have hv := mul_le_mul_of_nonneg_right hc ((productM X).pos P U)
  simp only [productM,productModel,ite_eq_left he,ite_eq_left hu,hh] at hv ⊢
  rw [one_mul] at hv
  exact hv.trans_eq (by ring)

theorem ladder (X : Mass) (hb : GoodBase b) (hp : Triple.pure S)
    (hs : ∀ p∈S,b < p) (hu : Disjoint S U)
    (hk : 4 ≤ k) (he : modP U ≤ E) (hf : ∀ p∈S,modP U*p^k ≤ E) :
    Budget X (productM X) E S U k := by
  induction S using Finset.strongInductionOn generalizing U k with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · let z := S.max' hn
      have hz : z∈S := max'_mem S hn
      have h₀ := (hp z hz).one_lt
      have hi (p : ℕ) (h : p∈S) : p ≤ z := le_max' S p h
      let P := S.filter fun p => p^(k+1) ≤ z^k
      let T := S \ P
      have hP : P ⊆ S := filter_subset _ _
      have hT : T ⊆ S := sdiff_subset
      have eq : P ∪ T = S := union_sdiff_of_subset hP
      have hv : z∉P := fun h => (pow_lt_pow_right₀ h₀ (Nat.lt_succ_self k)).not_ge (mem_filter.mp h).2
      have dis : Disjoint P T := disjoint_sdiff
      have hh : Budget X (productM X) E P U (k+1) := by
        refine ih P ⟨hP,fun h => hv (h hz)⟩ (fun p h => hp p (hP h)) (fun p h => hs p (hP h))
          (hu.mono_left hP) (by omega) he (fun p h => ?_)
        exact (Nat.mul_le_mul_left _ (mem_filter.mp h).2).trans (hf z hz)
      have hy := model_ratio X dis (show Disjoint (P∪T) U by rwa [eq])
        (density_cut hb (fun p h => hp p (hT h)) (fun p h => hs p (hT h))
          (fun p h => hi p (hT h)) hk (fun p h => lt_of_not_ge fun he =>
            (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hT h,he⟩)))
      rw [← eq]
      by_cases hk' : k=4
      · rw [hk'] at hh hy ⊢
        push_cast at hy
        exact initial X _ hh hy
      refine next_step X _ (by omega) hh hy dis ?_
      intro l hl V hV hn'
      rw [eq] at hV
      have hl' := hT hl
      have hd := disjoint_left.mp hu hl'
      have hx : modP (insert l U) = l*modP U := prod_insert hd
      have hmod : modP (insert l U) * z^(k-1) ≤ E := by
        rw [hx,mul_comm l,mul_assoc]
        refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hi l hl'))).trans ?_
        rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)]
        exact hf z hz
      refine ih V ⟨hV,fun h => hn' (h hl')⟩ (fun p h => hp p (hV h)) (fun p h => hs p (hV h))
        (disjoint_insert_right.mpr ⟨hn',hu.mono_left hV⟩) (by omega)
        ((Nat.le_mul_of_pos_right _ (by positivity)).trans hmod) ?_
      intro p h
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hi p (hV h)) _)).trans hmod
    have hh := exact_rem X (productM X) (D:=E) hp hu (by
      rw [not_nonempty_iff_eq_empty.mp hn,show modP ∅=1 from prod_empty,mul_one]
      exact he)
    exact le_add_of_le_of_nonneg hh (mul_nonneg (eps_pos _) ((productM X).pos _ _))

lemma compare (X : Mass) (hb : GoodBase b) (hp : Triple.pure S)
    (hs : ∀ p∈S,b < p) (hu : Disjoint S U)
    (hk : 4 ≤ k) (hw : 16 ≤ w) (hi : ∀ p∈S,p ≤ w) (hf : modP U*w^k ≤ E) :
    |X.val S U - X.val ∅ ∅*localDensity S/(modP U:ℝ)| ≤ remain X (productM X) E S U +
      eps k * (X.val ∅ ∅ * localDensity S/(modP U:ℝ)) := by
  have hh := ladder X hb hp hs hu hk ((Nat.le_mul_of_pos_right _ (by positivity)).trans hf)
    (fun p h => (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hi p h) _)).trans hf)
  simpa only [Budget,Weigh.err,productM,productModel,ite_eq_left hu] using hh

end
end Barycenter.Ladder

-- LadderBand
namespace Barycenter.Ladder
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {z b k R E a t u w m y : ℕ} {P T S U : SetN} {F : Finset (ℕ × ℕ)}

def band6 (w : ℕ) := (w^16).primesLE \ w.primesLE
lemma band_info6 {p : ℕ} (h : p∈band6 w) : p.Prime ∧ w < p ∧ p ≤ w^16 := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
  obtain ⟨h₃,h₄⟩ := Nat.mem_primesLE.mp h₁
  exact ⟨h₄,lt_of_not_ge (fun he => h₂ (Nat.mem_primesLE.mpr ⟨he,h₄⟩)),h₃⟩

def ramp (a : ℕ) : ℝ := c₀*(1/1000+16/(a:ℝ)-1)
def extra : ℕ → ℝ
  | 0 => 0
  | j+1 => extra j + (eps (10-j)-eps (10-j+1))*ramp (9+j)
lemma arithmetic :
    1/40 ≤ 3*(1-eps 20) - ((1+eps 11)*(278/100)+extra 7) := by
  norm_num [extra,eps,ramp,c₀]

lemma band_total (h : GoodBase w) :
    ∑ p∈band6 w,1/(p:ℝ) ≤ 278/100 := by
  have hw := h.1
  refine (Weighted.medium (a:=w) (k:=16) _ (by omega) h.2.1 h.2.2 (by decide)
    (fun _ hi => (band_info6 hi).1) (fun _ hi => (band_info6 hi).2.1.le)
    (fun _ hi => (band_info6 hi).2.2)).trans ?_
  unfold c₀
  push_cast
  rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

lemma band_tail (h : GoodBase w) (ht : T ⊆ band6 w) (ha : 1 ≤ a) (ha' : a ≤ 16)
    (hh : ∀ p∈T,w^a ≤ p) : ∑ p∈T,1/(p:ℝ) ≤ ramp a := by
  have hw := h.1
  have hp : 0 < log w := by linarith [h.2.2]
  refine (recip_sum h (Nat.le_self_pow (by omega : a ≠ 0) w)
    (Nat.pow_le_pow_right (by omega) ha') (fun p h => (band_info6 (ht h)).1)
    hh (fun p h => (band_info6 (ht h)).2.2)).trans ?_
  rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,
    Real.log_mul (by norm_num) hp.ne',Real.log_mul (by positivity) hp.ne']
  push_cast
  have hu := Real.log_le_sub_one_of_pos (by positivity : 0 < 16/(a:ℝ))
  rw [Real.log_div (by norm_num) (by positivity)] at hu
  unfold ramp c₀
  linarith

lemma eps_dec (k : ℕ) (hk : 4 ≤ k) : eps (k+1) ≤ eps k := by
  by_cases h : k=4
  · subst k;norm_num [eps]
  unfold eps
  rw [ite_eq_right (by omega : ¬ k+1 ≤ 4),ite_eq_right (by omega : ¬ k ≤ 4),
    show k+1-5=k-5+1 by omega,pow_succ,← mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (by norm_num)

end
end Barycenter.Ladder

-- LadderCap
namespace Barycenter.Ladder
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {z b k R E a t u w m y : ℕ} {P T S U : SetN} {F : Finset (ℕ × ℕ)}

variable {L : ℝ} {r : ℕ → ℝ}

lemma rise {x y c : ℝ} (h : x ≤ y) : min c y ≤ min c x + (y-x) := by
  rcases le_total c x with h'|h'
  · rw [min_eq_left h']
    linarith [min_le_left c y]
  rw [min_eq_right h']
  linarith [min_le_right c y]

lemma capped (h : GoodBase w) (hl : 0 ≤ L)
    (hs : ∀ p∈band6 w,∀ k : ℕ,4 ≤ k → p*w^k ≤ w^20 → r p ≤ eps k*L*(1/p))
    (j : ℕ) (hj : j ≤ 7) :
    ∑ p∈band6 w,min (r p) (eps (11-j)*L*(1/p)) ≤
      eps 11*L*(∑ p∈band6 w,1/(p:ℝ))+extra j*L := by
  induction j with
  | zero =>
    rw [extra,zero_mul,add_zero,Nat.sub_zero,mul_sum]
    exact sum_le_sum fun _ _ => min_le_right _ _
  | succ j ih =>
    specialize ih (by omega)
    let k := 10-j
    have hk : 4 ≤ k := by unfold k;omega
    have hu : 11-(j+1)=k := by unfold k;omega
    have hv : 11-j=k+1 := by unfold k;omega
    rw [hv] at ih
    rw [hu]
    let a := 9+j
    let T := (band6 w).filter fun p => w^a < p
    let D := eps k-eps (k+1)
    have hd : 0 ≤ D := sub_nonneg.mpr (eps_dec k hk)
    have hi := band_tail (T:=T) (a:=a) h (filter_subset _ _)
      (by unfold a;omega) (by unfold a;omega) (fun p h => (mem_filter.mp h).2.le)
    have hb := mul_le_mul_of_nonneg_left hi (show 0 ≤ D*L by positivity)
    rw [mul_sum] at hb
    unfold T at hb
    rw [sum_filter] at hb
    have hh := add_le_add ih hb
    rw [← sum_add_distrib] at hh
    refine le_trans (sum_le_sum ?_) (hh.trans_eq ?_)
    · intro p hp
      split
      next =>
        have hs' := rise (c:=r p) (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (eps_dec k hk) hl) (by positivity : (0:ℝ) ≤ 1/(p:ℝ)))
        unfold D
        exact hs'.trans_eq (by ring)
      next hp' =>
        have hh' : p*w^(k+1) ≤ w^20 := by
          refine (Nat.mul_le_mul_right _ (le_of_not_gt hp')).trans_eq ?_
          rw [← pow_add,show a+(k+1)=20 by unfold a k;omega]
        rw [min_eq_left (hs _ hp _ (by omega) hh'),add_zero]
        exact min_le_left _ _
    rw [extra]
    unfold D k a
    ring

lemma tally_score (h : GoodBase w) (hl : 0 ≤ L)
    (hs : ∀ p∈band6 w,∀ k : ℕ,4 ≤ k → p*w^k ≤ w^20 → r p ≤ eps k*L*(1/p)) :
    ∑ p∈band6 w,r p ≤ eps 11*L*(∑ p∈band6 w,1/(p:ℝ))+extra 7*L := by
  refine le_trans (sum_le_sum ?_) (capped h hl hs 7 le_rfl)
  intro p hp
  refine le_min le_rfl (hs _ hp _ (by decide) ?_)
  exact (Nat.mul_le_mul_right _ (band_info6 hp).2.2).trans_eq (by rw [← pow_add])

end
end Barycenter.Ladder

-- LadderScore
namespace Barycenter.Ladder
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {z b k R E a t u w m y : ℕ} {P T S U : SetN} {F : Finset (ℕ × ℕ)}

lemma squares6 (hw : 16 ≤ w) : ∑ l∈band6 w,1/((l:ℝ)*l) ≤ 1/(w:ℝ) := by
  let v := w/2*2
  have hv : 14 ≤ v := by unfold v; omega
  have hs := Sifting.square_sum (band6 w) hv (by unfold v;omega)
    (fun _ hi => (band_info6 hi).1) (fun i hi => by have := (band_info6 hi).2.1;unfold v;omega)
  rw [← Rat.cast_le (K:=ℝ)] at hs
  push_cast at hs
  refine hs.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
  exact_mod_cast (show w≤2*v by unfold v;omega)


def scorer6 (X : Mass) (P : SetN) (w : ℕ) := 3*X.val P ∅ - ∑ l∈band6 w,X.val P {l}



lemma scorer_lower6 (X : Mass) (hP : P ⊆ w.primesLE) (hlo : ∀ i∈P,b < i)
    (hb : GoodBase b) (hw' : GoodBase w) (he : w^20 ≤ E) :
    X.val ∅ ∅/(1080*(log w)^4) ≤ scorer6 X P w + 4*errTotal X (P∪band6 w) E := by
  have hb' := hb.1
  have hw : 16 ≤ w := by have := hw'.1;omega
  let Y := productM X
  let D := P∪band6 w
  let L := X.val ∅ ∅ * localDensity P
  have hL : 0 ≤ L := mul_nonneg (X.pos ∅ ∅) (real_density P)
  have hp : Triple.pure P := fun i hi => (Nat.mem_primesLE.mp (hP hi)).2
  have hi (i : ℕ) (hi : i∈P) := (Nat.mem_primesLE.mp (hP hi)).1
  have hd : Disjoint P (band6 w) := disjoint_left.mpr fun i h h' => (band_info6 h').2.1.not_ge (hi i h)
  let r := fun p => X.val P {p} - remain X Y E P {p} - L*(1/(p:ℝ))
  have hr (p : ℕ) (hh : p∈band6 w) (k : ℕ) (hk : 4 ≤ k) (hm : p*w^k ≤ w^20) :
      r p ≤ eps k * L * (1/p) := by
    have hv := Barycenter.Ladder.compare (E:=E) X hb hp hlo
      (Disjoint.mono_right (singleton_subset_iff.mpr hh) hd) hk hw hi
        (by simpa [modP] using hm.trans he)
    rw [modP,prod_singleton] at hv
    change |X.val P {p} - L/p| ≤ remain X Y E P {p} + eps k * (L/p) at hv
    unfold r
    rw [mul_one_div,mul_one_div,mul_div_assoc (eps k) L]
    linarith [(abs_le.mp hv).2]
  have hh := tally_score hw' hL hr
  unfold r at hh
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum] at hh
  have hv := mul_le_mul_of_nonneg_left (band_total hw')
    (show 0 ≤ (1+eps 11)*L by have := eps_pos 11;positivity)
  have hv' := bundled X Y E hd
  have hm₀ := Barycenter.Ladder.compare (E:=E) (k:=20) X hb hp hlo
    (disjoint_empty_right _) (by decide) hw hi (by simpa [modP] using he)
  rw [modP,prod_empty,Nat.cast_one,div_one] at hm₀
  change |X.val P ∅ - L| ≤ remain X Y E P ∅ + eps 20 * L at hm₀
  have he₀ := rem_mono X Y (D:=E) (show P ⊆ D from subset_union_left) ∅
  have hlower : 1/(27*(log w)^4) ≤ localDensity P := by
    refine (Sifting.high_density P hw hp (fun l h => (by omega : 16 ≤ b).trans_lt (hlo l h)) hi).trans ?_
    refine prod_le_prod₀ ?_ ?_
    · intro i h
      have hh : (16:ℝ) < i := by exact_mod_cast (by omega : 16 ≤ b).trans_lt (hlo i h)
      rw [sub_nonneg,div_le_iff₀ (by linarith : (0:ℝ) < i)]
      linarith
    intro i _
    apply sub_le_sub_left
    rw [← one_div]
    gcongr
    norm_num
  have hmain : X.val ∅ ∅/(1080*(log w)^4) ≤ L/40 := by
    unfold L
    rw [show X.val ∅ ∅/(1080*(log w)^4) = (X.val ∅ ∅*(1/(27*(log w)^4)))/40 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlower (X.pos ∅ ∅)) (by norm_num)

  unfold scorer6
  change _ ≤ _ + 4*remain X Y E D ∅
  linarith only [hmain,hh,hv,hv',(abs_le.mp hm₀).1,he₀,mul_le_mul_of_nonneg_right arithmetic hL]

end
end Barycenter.Ladder

-- LadderRow
namespace Barycenter.Ladder
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Eight
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

variable {N H : ℕ} {J : Plane N H} {X Y Z : ℝ}
lemma square_cost6 (h : Bound J X Y Z) (hw : 16 ≤ w) :
    ∑ l∈band6 w, J.raw.val ∅ {l*l} ≤ 3*(N:ℝ)^3*(X*Y*Z)/(w:ℝ) := by
  have hp : 0 ≤ X*Y*Z := mul_nonneg (mul_nonneg h.x h.y) h.z
  refine (sum_le_sum (fun l hl => force_d h (Nat.mul_pos (band_info6 hl).1.pos
    (band_info6 hl).1.pos))).trans ?_
  simp only [Nat.cast_mul]
  simpa only [mul_sum,← mul_div_assoc,mul_one] using
    mul_le_mul_of_nonneg_left (squares6 hw) (show 0 ≤ 3*(N:ℝ)^3*(X*Y*Z) by positivity)

def marks6 (w u : ℕ) := (band6 w).filter fun p => p ∣ u

lemma tally6 (hw : 1 ≤ w) (hu : Rough w.primesLE u) (ht : u < w^82)
    (few : (marks6 w u).card ≤ 2) (sqfree : ∀ l∈band6 w,¬l*l ∣ u) :
    u.primeFactorsList.length ≤ 6 := by
  have hu' := hu.1
  let Y := w^16
  let xs := u.primeFactorsList
  let sm := xs.filter (fun v => decide (v ≤ Y))
  let lg := xs.filter (fun v => decide (Y < v))
  have split : sm.length+lg.length = u.primeFactorsList.length := list_partition xs Y

  have hband (l : ℕ) (hl : l∈sm) : l∈band6 w := by
    obtain ⟨hl,hle⟩ := List.mem_filter.mp hl
    have hp := Nat.prime_of_mem_primeFactorsList hl
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨of_decide_eq_true hle,hp⟩,fun h =>
      hu.2 l h (Nat.dvd_of_mem_primeFactorsList hl)⟩
  have nd : sm.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro l
    by_cases h : l ∈ sm
    · have hp := Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp h).1
      have hh := List.Sublist.count_le l (show sm.Sublist xs from List.filter_sublist)
      unfold xs at hh
      rw [Nat.primeFactorsList_count_eq] at hh
      by_contra! hbig
      have hdiv := (hp.pow_dvd_iff_le_factorization (by omega : u ≠ 0)).mpr
        (show 2 ≤ u.factorization l by omega)
      rw [sq] at hdiv
      exact sqfree l (hband l h) hdiv
    rw [List.count_eq_zero_of_not_mem h]; decide
  have sub : sm.toFinset ⊆ marks6 w u := by
    intro l h
    have hl := List.mem_toFinset.mp h
    exact mem_filter.mpr ⟨hband l hl,Nat.dvd_of_mem_primeFactorsList (List.mem_filter.mp hl).1⟩
  have hc : sm.length ≤ 2 := by
    rw [← List.toFinset_card_of_nodup nd]
    exact (card_le_card sub).trans few
  have big (ys : List ℕ) (hy : ∀ l ∈ ys, w ≤ l) :
      w^(ys.length+15*(ys.filter (fun v => decide (Y < v))).length) ≤ ys.prod := by
    induction ys with
    | nil => simp
    | cons l ys ih =>
      have hi := ih (fun i h => hy i (by simp [h]))
      rw [List.length_cons,List.prod_cons]
      by_cases hh : Y < l
      · simp only [List.filter_cons,decide_eq_true hh,ite_true,List.length_cons]
        refine le_trans ?_ (Nat.mul_le_mul hh.le hi)
        unfold Y
        rw [← pow_add]
        exact Nat.pow_le_pow_right hw (by omega)
      simp only [List.filter_cons,decide_eq_false hh,Bool.false_eq_true,ite_false]
      refine le_trans ?_ (Nat.mul_le_mul (hy l (by simp)) hi)
      rw [← pow_succ']
      exact Nat.pow_le_pow_right hw (by omega)
  have low (i : ℕ) (hi : i∈xs) : w ≤ i :=
    (lt_of_not_ge fun h => hu.2 i (Nat.mem_primesLE.mpr ⟨h,Nat.prime_of_mem_primeFactorsList hi⟩)
      (Nat.dvd_of_mem_primeFactorsList hi)).le
  have hv : w^(xs.length+15*lg.length) ≤ u :=
    (big xs low).trans_eq (Nat.prod_primeFactorsList (by omega))
  change sm.length+lg.length=xs.length at split
  change xs.length ≤ 6
  by_contra! hn
  exact ht.not_ge ((Nat.pow_le_pow_right hw (by omega)).trans hv)

def Pass6 (m y w : ℕ) :=
  ∃ q r : ℕ, Pair m q ∧ r < m ∧ r.Prime ∧ q ≠ r ∧ Mid m q ∧ q+r=y ∧
    Rough w.primesLE (m-r) ∧ (m-r).primeFactorsList.length ≤ 6

lemma defective6 {i : ℕ} (h : Triple.box t u m y) (hi : i∈Triple.segment t u)
    (hw : 16 ≤ w) (ht : 20*t < w^82) (hn : ¬Pass6 m y w)
    (he : i≠y/2) (hf : trueW z m y i ≠ 0) (hh : validHit y (m+i) w.primesLE ∅) :
    (3:ℝ) ≤ (∑ l∈band6 w,test (validHit y (m+i) w.primesLE {l})) +
      3*(∑ l∈band6 w,test (validHit y (m+i) ∅ {l*l})) := by
  obtain ⟨_,hm,hy,hc,_,_,hr,hl⟩ := inside h hi
  have hd (p : ℕ) (hp : p ∣ m-(y-i)) : m+i ≡ y [MOD p] := by
    exact ((Nat.modEq_iff_dvd' (by omega : y ≤ m+i)).mpr
      (by rwa [show m+i-y=m-(y-i) by omega])).symm
  by_cases sq : ∃ l∈band6 w, l*l ∣ m-(y-i)
  · obtain ⟨l,h₁,h₂⟩ := sq
    have hs : validHit y (m+i) ∅ {l*l} := by simp [validHit,hd _ h₂]
    refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => test_pos _) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum
      (f:=fun p => test (validHit y (m+i) ∅ {p*p})) (fun _ _ => test_pos _) h₁) (by norm_num : (0:ℝ)≤3))
    rw [test,ite_eq_left hs,mul_one]
  push Not at sq
  have hfew : 3 ≤ (marks6 w (m-(y-i))).card := by
    by_contra! hg
    apply hn
    unfold trueW at hf
    obtain ⟨ha,h₃⟩ := mul_ne_zero_iff.mp hf
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ha
    have hrw : Rough w.primesLE (m-(y-i)) := ⟨hl,fun p hp hv => hh.1 p hp (hd p hv)⟩
    exact ⟨i,y-i,⟨hm,prime_of_weight (norm_ne_zero_iff.mp h₁),
      prime_of_weight (norm_ne_zero_iff.mp h₂)⟩,hr,prime_of_weight (norm_ne_zero_iff.mp h₃),
        by omega,hc,by omega,hrw,tally6 (by omega) hrw
          (((Nat.sub_le _ _).trans h.2.2.1).trans_lt ht) (by omega) sq⟩
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => test_pos _))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show marks6 w (m-(y-i)) ⊆ band6 w from filter_subset _ _) (fun _ _ _ => test_pos _))
  rw [sum_congr (g:=fun _ => (1:ℝ)) rfl (fun l h₁ => ?_),sum_const,nsmul_eq_mul,mul_one]
  · exact_mod_cast hfew
  have hs : validHit y (m+i) w.primesLE {l} :=
    ⟨hh.1,by simp [hd _ (mem_filter.mp h₁).2]⟩
  rw [test,ite_eq_left hs]


lemma row_cost6 (h : Triple.box t u m y) (hw : 16 ≤ w) (ht : 20*t < w^82)
    (hn : ¬Pass6 m y w) (z : ℕ) :
    3*(trueMass u t m y z).val w.primesLE ∅ ≤
      3*scaleFactor t + (∑ l∈band6 w,(trueMass u t m y z).val w.primesLE {l}) +
      3*(∑ l∈band6 w,(trueMass u t m y z).val ∅ {l*l}) := by
  have hp := log_nonneg (by exact_mod_cast (show 1 ≤ t by have := h.1;omega) : (1:ℝ) ≤ t)
  have hn' : 0 ≤ scaleFactor t := by unfold scaleFactor;positivity
  have hd : (∑ i∈Triple.segment t u,if i=y/2 then 3*scaleFactor t else 0) ≤ 3*scaleFactor t := by
    rw [sum_ite_eq']
    split <;> first | exact le_rfl | positivity
  refine le_trans ?_ (add_le_add_left (add_le_add_left hd _) _)
  simp only [trueMass,measured,empty_union]
  conv_rhs =>
    lhs
    rhs
    rw [sum_comm]
  conv_rhs =>
    rhs
    rhs
    rw [sum_comm]
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← mul_sum,← mul_sum]
  have hh' : 0 ≤ trueW z m y i := by unfold trueW;positivity
  have ht' (S : SetN) (f : ℕ → ℕ) : 0 ≤ trueW z m y i *
      ∑ l∈band6 w,test (validHit y (m+i) S {f l}) :=
    mul_nonneg hh' (sum_nonneg fun _ _ => test_pos _)
  have ha := ht' w.primesLE (fun l => l)
  have hb := mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) (ht' ∅ (fun l => l*l))
  by_cases hh : validHit y (m+i) w.primesLE ∅
  · rw [test,ite_eq_left hh,mul_one]
    split
    next =>
      refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_left ?_ (by norm_num)) ha) hb
      obtain ⟨h₁,_,_,_,h₂,h₃,_⟩ := inside h hi
      have hs := psmall h.1 z
      unfold trueW scaleFactor
      rw [pow_succ,pow_two]
      exact mul_le_mul (mul_le_mul (hs _ h₁) (hs _ h₂) (norm_nonneg _) (by positivity))
        (hs _ h₃) (norm_nonneg _) (by positivity)
    next he =>
      by_cases hf : trueW z m y i = 0
      · simp [hf]
      rw [zero_add,mul_comm 3,← mul_assoc 3, mul_comm 3 (trueW _ _ _ _),mul_assoc,← mul_add]
      exact mul_le_mul_of_nonneg_left (defective6 h hi hw ht hn he hf hh) hh'
  rw [test,ite_eq_right hh,mul_zero,mul_zero]
  exact add_nonneg (add_nonneg (by split <;> positivity) ha) hb

end
end Barycenter.Ladder

-- LadderChoice
namespace Barycenter.Ladder
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Eight
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a A : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

structure Stages6 (t z b k R w A : ℕ) : Prop where
  h0 : ready t A z
  h1 : 16 ≤ b
  h2 : b ≤ z
  h3 : b ≤ w
  h4 : w ≤ R
  h5 : b^130*z^89 ≤ t
  h6 : b^k*w^20 ≤ R
  h7 : 6000*b*R^4 ≤ edgeN t

lemma first_stage6 (h : Board t u F) (hw : window t u) (hs : Stages6 t z b k R w A) :
    (F.card:ℝ)*lossMain t z ≤
      ((boardPlane h z).thin b.primesLE).val ∅ ∅ + ((b^130:ℕ):ℝ)^2*unitPrice t A := by
  have hz := hs.h0.2.2.1
  have hd : b^130 ≤ t := (Nat.le_mul_of_pos_right _ (by positivity : 0 < z^89)).trans hs.h5
  have hh (x : ℕ × ℕ) (hx : x∈F) :=
    true_lower (h x hx).1 (h x hx).2 hz hs.h5 (Nat.primesLE_mono hs.h2)
      (show 2 ≤ b by have := hs.h1;omega) (Subset.refl _) le_rfl
  have he := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at he
  rw [split_identity,union_empty]
  exact he.trans (add_le_add_right (total_budget hs.h0 hw.2.1 hw.2.2 hd F h.in_grid) _)

structure Better6 (t a z b k R w : ℕ) : Prop extends Stages6 t z b k R w (K a) where
  lb : (log t)^(B a) ≤ (b:ℝ)
  ub : ((b^130:ℕ):ℝ) ≤ (log t)^(J a)
  tailb : tail b k ≤ 1/(b:ℝ)
  rt : R ≤ t
  tw : t < (w+1)^82

  cap : 20*t < w^82
  frm : From w
  ln : 1000 ≤ log w
  hb : 1000 ≤ b
  fb : From b
  lb' : 1000 ≤ log b

lemma choose6 (W : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ w : ℕ, W ≤ w ∧ 6000 ≤ w ∧ w^326 ≤ t ∧ t < (w+1)^326 := by
  let V := max W 6000
  filter_upwards [eventually_ge_atTop (V^326)] with t ht
  rcases select_level t 326 (by decide) with h|⟨w,_,hw,hw'⟩
  · exact False.elim (h.not_ge ((Nat.pow_le_pow_left
      (by unfold V;omega : 8 ≤ V) 326).trans ht))
  have hv : V ≤ w := by
    by_contra! hh
    exact hw'.not_ge ((Nat.pow_le_pow_left hh 326).trans ht)
  exact ⟨w,(le_max_left _ _).trans hv,(le_max_right _ _).trans hv,hw,hw'⟩


lemma select6 (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ z b k R w : ℕ, Better6 t a z b k R w := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨W,hW⟩ := eventually_atTop.mp ((level_exists (B a)).and ((hg.eventually_ge_atTop 1000).and
    (eventually_from.and (eventually_ge_atTop (2^326)))))
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (1000:ℕ)).and
    (eventually_from.and (hg.eventually_ge_atTop 1000)))
  filter_upwards [first_level a,choose6 W,hg.eventually_ge_atTop (B₀:ℝ)] with t h₁ h₂ h₃
  change (B₀:ℝ) ≤ log t at h₃
  obtain ⟨z,k',hz,hr⟩ := h₁
  obtain ⟨w,hw,hw',hs,ht⟩ := h₂
  obtain ⟨⟨b,k,hb⟩,hl,hf,hbig⟩ := hW w hw
  have h := hb w le_rfl (by omega)
  change 1000 ≤ log w at hl
  have hl' := hr.2.1
  have hlog : 1 ≤ log t := by linarith only [hl']
  have hp : 1 ≤ log w := by linarith only [hl]
  have hw₁ : w^81 ≤ t := (Nat.pow_le_pow_right (by omega) (by decide : 81≤326)).trans hs
  have hw₂ : w ≤ w^81 := Nat.le_self_pow (by decide) _
  have hw₃ : log w ≤ log t :=
    Real.log_le_log (by positivity) (by exact_mod_cast hw₂.trans hw₁)
  have hx : log t ≤ (log w)^2 := log_cross hw' ht hr.1 (by norm_num;linarith only [hl])
  have hb₁ := h.1
  have hb₂ : ((b^130:ℕ):ℝ) ≤ (log t)^(J a) := by
    rw [J,pow_mul,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity)
      (h.2.2.2.1.trans (pow_le_pow_left₀ (by linarith only [hp]) hw₃ _)) _
  have hb₃ : b^130 ≤ z := by
    have he : J a ≤ 2*(K a+6) := by unfold K;omega
    exact_mod_cast hb₂.trans ((pow_le_pow_right₀ hlog he).trans hz.2.2.1)
  have hb₄ : b ≤ w := (Nat.le_self_pow (by omega : k+200 ≠ 0) b).trans h.2.2.2.2.2
  have hb₅ : b^k ≤ w := (Nat.pow_le_pow_right (by omega) (by omega : k ≤ k+200)).trans h.2.2.2.2.2
  have hc : 20*t < (w^4)^82 := by rw [← pow_mul];exact cap_aux8 hw' hbig ht
  have hm : b^k*(w^4)^20 ≤ w^81 := by
    rw [← pow_mul]
    exact (Nat.mul_le_mul_right _ hb₅).trans_eq (pow_succ' w 80).symm
  have hz' := hz.1
  have hlow : (log t)^(B a) ≤ (b:ℝ) := (pow_le_pow_left₀ (by linarith only [hlog]) hx (B a)).trans
      (by rw [← pow_mul];exact (pow_le_pow_right₀ hp (by omega : 2*B a ≤ 2*(B a+6))).trans h.2.2.1)
  have he := pow_le_pow_right₀ hlog (by unfold B;omega : 1 ≤ B a)
  rw [pow_one] at he
  obtain ⟨hb',hf',hlb'⟩ := hB₀ b (by exact_mod_cast h₃.trans (he.trans hlow))
  have hw₄ : w ≤ w^4 := Nat.le_self_pow (by decide) _
  refine ⟨z,b,k,w^81,w^4,⟨⟨hr,hb₁,(Nat.le_self_pow (by decide : (130:ℕ) ≠ 0) b).trans hb₃,
    hb₄.trans hw₄,Nat.pow_le_pow_right (by omega) (by decide),?_,hm,?_⟩,
    hlow,hb₂,tail_unit h,hw₁,?_,hc,?_,?_,hb',hf',hlb'⟩⟩
  · refine (Nat.mul_le_mul_right _ hb₃).trans ?_
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by omega) (by omega : 89+1≤k'+200)).trans hz.2.2.2.2.2
  · refine (Nat.mul_le_mul_right ((w^81)^4) (Nat.mul_le_mul hw' hb₄)).trans ?_
    rw [← sq,← pow_mul,← pow_add]
    exact ((Nat.pow_le_pow_right (by omega) (by decide : 2+81*4 ≤ 326)).trans hs).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0<100))
  · exact ((Nat.le_mul_of_pos_left _ (by decide : 0<20)).trans_lt hc).trans_le
      (Nat.pow_le_pow_left (Nat.le_succ _) _)
  · exact fun x hh => hf x ((Nat.cast_le.mpr hw₄).trans hh)
  · exact (by linarith only [hl] : 1000 ≤ log w).trans
      (Real.log_le_log (by positivity) (by exact_mod_cast hw₄))

end
end Barycenter.Ladder

-- LadderStage
namespace Barycenter.Ladder
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Eight
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

def sqMain6 (t w : ℕ) :=
   3*(edgeN t:ℝ)^3*(1*(4*log t)^2*(4*log t))/(w:ℝ)

lemma score_cost6 (h : Board t u F) (hu : window t u) (hs : Better6 t a z b k R w)
    (hf : ∀ x∈F,¬Pass6 x.1 x.2 w) :
    scorer6 ((boardPlane h z).thin b.primesLE) (w.primesLE \ b.primesLE) w ≤
      (F.card:ℝ)*(3*scaleFactor t) + 3*sqMain6 t w := by
  have hw := hs.h1.trans hs.h3
  have hh := sum_le_sum (s:=F) fun x hx => row_cost6 (h x hx).1 hw hs.cap (hf x hx) z
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum] at hh
  conv_rhs at hh =>
    lhs
    rhs
    rw [sum_comm]
  conv_rhs at hh =>
    rhs
    rhs
    rw [sum_comm]
  have hv := square_cost6 (Combine.bounded h hu.1 hu.2.2 z) hw
  simp_rw [full_any] at hv
  simp_rw [scorer6,split_any,union_sdiff_of_subset (Nat.primesLE_mono hs.h3)]
  unfold sqMain6
  linarith only [hh,hv]

lemma stage6 (h : Board t u F) (hu : window t u) (hs : Better6 t a z b k R w)
    (hf : ∀ x∈F,¬Pass6 x.1 x.2 w) :
    ∃ L : ℝ, L^8 ≤ loss8 t b R ∧
      ((boardPlane h z).thin b.primesLE).val ∅ ∅/(1080*(log w)^4) ≤
        (F.card:ℝ)*(3*scaleFactor t) + 3*sqMain6 t w + 4*(L + priceMain t b k R) := by
  let P := w.primesLE \ b.primesLE
  have hv (i : ℕ) (hi : i∈P) : b < i ∧ i ≤ w := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    have hh := Nat.mem_primesLE.mp h₁
    exact ⟨lt_of_not_ge fun he => h₂ (Nat.mem_primesLE.mpr ⟨he,hh.2⟩),hh.1⟩

  have hw := hs.h1.trans hs.h3
  have hr := hw.trans hs.h4
  have hp : Weigh.medium P b R := ⟨fun _ h => (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2,
    fun i hi => ⟨(hv i hi).1,(hv i hi).2.trans hs.h4⟩⟩
  have hu' : w^16 ≤ R := (Nat.pow_le_pow_right (by omega) (by decide : 16 ≤ 20)).trans
    ((Nat.le_mul_of_pos_left _ (pow_pos (by have := hs.h1;omega) _)).trans hs.h6)
  have hq : Weigh.medium (P∪band6 w) b R := by
    refine ⟨fun l hl => ?_,fun l hl => ?_⟩
    · exact (mem_union.mp hl).elim (hp.1 l) fun h' => (band_info6 h').1
    exact (mem_union.mp hl).elim (hp.2 l) fun h' =>
      ⟨hs.h3.trans_lt (band_info6 h').2.1,(band_info6 h').2.2.trans hu'⟩
  have hb := Combine.bounded h hu.1 hu.2.2 z
  have he := Faces.short_faces hq (by have := hs.h1;omega) hr (hs.h3.trans hs.h4) hs.h6 hs.h7 hb
  refine ⟨_,he,?_⟩
  have hd := scorer_lower6 ((boardPlane h z).thin b.primesLE)
    (show P ⊆ w.primesLE from sdiff_subset) (fun i hi => (hv i hi).1) ⟨hs.hb,hs.fb,hs.lb'⟩
    ⟨hs.hb.trans hs.h3,hs.frm,hs.ln⟩ (le_refl (w^20))
  exact hd.trans (add_le_add (score_cost6 h hu hs hf)
    (mul_le_mul_of_nonneg_left (total_error hq hs.h1 hr hb _ _) (by norm_num)))

end
end Barycenter.Ladder

-- LadderSmall
namespace Barycenter.Ladder
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Eight
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

lemma loss_small6 (h : Better6 t a z b k R w) (hl : Large t) {L : ℝ} (he : L^8 ≤ loss8 t b R) :
    L ≤ toler t a := by
  let V := log t
  have hv : 1 ≤ V := by unfold V;linarith [hl.h₁]
  have hp : 0 < V := by linarith
  have hR := h.h1.trans (h.h3.trans h.h4)
  have hr : 0 ≤ log R := log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))
  have hrr : log R ≤ V := log_le_log (by positivity) (by exact_mod_cast h.rt)
  have hd := (pow_le_pow_right₀ hv (by unfold B;omega :
    (a+12)*8+1+280 ≤ B a)).trans h.lb
  refine le_of_pow_le_pow_left₀ (by decide : (8:ℕ)≠0) (by unfold toler; have : 0<log t:=hp; positivity)
    (he.trans ?_)
  have hu := squeeze hl.h₂ (by positivity : 0 ≤ (t:ℝ)^24) hv hd
  unfold loss8 edgeN
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrr 256)
    (by positivity : 0 ≤ (100*(t:ℝ))^24*(1*(4*log t)^2*(4*log t))^8*(256*Real.exp 4352))
      |> fun hv => div_le_div_of_nonneg_right hv (by positivity : 0 ≤ (b:ℝ))) ?_
  refine le_trans (le_of_eq ?_) (hu.trans_eq ?_)
  · unfold V; ring
  unfold toler
  rw [div_pow,← pow_mul,← pow_mul]

lemma price_small6 (h : Better6 t a z b k R w) (hl : Large t) :
    priceMain t b k R ≤ toler t a := by
  have hv : 1 ≤ log t := by linarith [hl.h₁]
  have hp : 0 < log t := by linarith
  have hR := h.h1.trans (h.h3.trans h.h4)
  have hr : 0 ≤ log R := log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))
  have hrr : log R ≤ log t := log_le_log (by positivity) (by exact_mod_cast h.rt)
  have hd := (pow_le_pow_right₀ hv (by unfold B;omega : a+12+1+4 ≤ B a)).trans h.lb
  refine le_trans ?_ (squeeze hl.h₃ (by positivity : 0 ≤ (t:ℝ)^3) hv hd)
  unfold priceMain price edgeN
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have ht := tail_pos b k
  calc
    _ ≤ 6*(100*(t:ℝ))^3*(1*(4*log t)^2*(4*log t))*(1/(b:ℝ)) * (Real.exp 17 * log t) := by
      have := h.tailb
      gcongr
    _ = _ := by ring

lemma budget_small6 (h : Better6 t a z b k R w) (hl : Large t) :
    ((b^130:ℕ):ℝ)^2*unitPrice t (K a) ≤ toler t a := by
  have hv : 1 ≤ log t := by linarith [hl.h₁]
  have hp : 0 < log t := by linarith
  have hc : 96*1024000*(100:ℝ)^2 ≤ log t := by linarith [hl.h₁]
  have hd := pow_le_pow_right₀ hv (by unfold K;omega : a+12+1+(J a*2+2) ≤ K a)
  refine le_trans ?_ (squeeze hc (by positivity : 0 ≤ (t:ℝ)^3) hv hd)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h.ub 2)
    (by unfold unitPrice scaleD; positivity : 0 ≤ unitPrice t (K a))).trans_eq ?_
  unfold unitPrice scaleD
  rw [Nat.cast_mul,Nat.cast_ofNat,pow_add (log t) (J a*2) 2,pow_mul]
  ring

lemma square_small6 (h : Better6 t a z b k R w) (hl : Large t) :
    sqMain6 t w ≤ toler t a := by
  have hv : 1 ≤ log t := by linarith [hl.h₁]
  have hc : 3*(100:ℝ)^3*64 ≤ log t := by linarith [hl.h₁]
  have hd := ((pow_le_pow_right₀ hv (by unfold B;omega : a+12+1+3 ≤ B a)).trans h.lb).trans
    (Nat.cast_le.mpr h.h3)
  refine le_trans (le_of_eq ?_) (squeeze hc (by positivity : 0 ≤ (t:ℝ)^3) hv hd)
  unfold sqMain6 edgeN
  rw [Nat.cast_mul,Nat.cast_ofNat]
  ring

end
end Barycenter.Ladder

-- LadderBoard
namespace Barycenter.Ladder
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Eight
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

lemma economy6 {L T F V : ℝ} (hl : 10^14 ≤ L) (ht : L^12 ≤ T)
    (hf : 0 ≤ F) (hv : 0 ≤ V)
    (he : F*(T/(9600*L^4)) ≤ 1080*L^4*(F*(3*(4*L)^3) + (3*V+4*(V+V)))+V) :
    F*T ≤ L^12*V := by
  have hp : 1 ≤ L := by linarith
  have hp' : 0 < L := by linarith
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at he
  have hh : 2*(1080*L^4*(F*(3*(4*L)^3))*(9600*L^4)) ≤ F*T := by
    have h₀ : 2*1080*3*64*9600*L^11 ≤ T := by
      refine le_trans ?_ ht
      rw [show L^12=L^11*L from pow_succ _ 11,mul_comm (L^11)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_left h₀ hf]
  have h₁ : 2*(1080*L^4*(3*V+4*(V+V))+V)*(9600*L^4) ≤ L^12*V := by
    have h₂ := pow_le_pow_right₀ hp (by decide : (4:ℕ) ≤ 8)
    have h₃ := pow_le_pow_right₀ hp (by decide : (9:ℕ) ≤ 12)
    have hu := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ L^8)
    linarith [mul_le_mul_of_nonneg_right h₂ hv,mul_le_mul_of_nonneg_right h₃ hv,
      mul_le_mul_of_nonneg_right hu hv, show 0 ≤ L^8*V by positivity]
  linarith only [he,hh,h₁]

theorem board6 (h : Board t u F) (hu : window t u) (hs : Better6 t a z b k R w)
    (hl : Large t) (hf : ∀ x∈F,¬Pass6 x.1 x.2 w) :
    (F.card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  have ht := hu.1
  have hp : 0 < log t := by linarith [hl.h₁]
  have hz := hs.h0.2.2.1
  have hz' : z ≤ t := (Nat.le_self_pow (by decide : (88:ℕ) ≠ 0) _).trans hs.h0.2.2.2.1
  have hw := hs.h1.trans hs.h3
  have hw' : w ≤ t := hs.h4.trans hs.rt
  have hz₁ : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
  have hw₁ : 0 < log w := log_pos (by exact_mod_cast (show 1 < w by omega))
  have hz₂ := log_le_log (by positivity : 0 < (z:ℝ)) (by exact_mod_cast hz' : (z:ℝ) ≤ t)
  have hw₂ := log_le_log (by positivity : 0 < (w:ℝ)) (by exact_mod_cast hw' : (w:ℝ) ≤ t)
  have hv : 0 ≤ toler t a := by unfold toler; positivity
  have h₁ := first_stage6 h hu hs.toStages6
  obtain ⟨L,hL,h₂⟩ := stage6 h hu hs hf
  have he := h₂.trans (add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_left (square_small6 hs hl) (by norm_num : (0:ℝ) ≤ 3)) _)
    (mul_le_mul_of_nonneg_left (add_le_add (loss_small6 hs hl hL)
      (price_small6 hs hl)) (by norm_num : (0:ℝ) ≤ 4)))
  rw [div_le_iff₀ (by positivity),mul_comm _ (1080*(log w)^4)] at he
  have hev : ((boardPlane h z).thin b.primesLE).val ∅ ∅ ≤
      1080*(log t)^4*((F.card:ℝ)*(3*(4*log t)^3)+ (3*toler t a + 4*(toler t a+toler t a))) := by
    unfold scaleFactor at he
    rw [add_assoc] at he
    exact he.trans (by gcongr)
  have h₀ : (t:ℝ)/(9600*(log t)^4) ≤ lossMain t z := by unfold lossMain;gcongr
  have hh := (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℝ) F.card)).trans
    (h₁.trans (add_le_add hev (budget_small6 hs hl)))
  have hh' := economy6 hl.h₁ hl.h₄ (Nat.cast_nonneg _) hv hh
  unfold toler at hh'
  rw [pow_add,← mul_div_assoc,le_div_iff₀ (by positivity)] at hh'
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ)*(log t)^12 by positivity)
  linarith only [hh']

end
end Barycenter.Ladder

-- LadderParent
namespace Barycenter.Ladder
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Eight
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

def Strict6 (t u : ℕ) := 1 < u ∧ u.primeFactorsList.length ≤ 6 ∧
  ∀ p : ℕ,p.Prime → p∣u → t < p^82

def Accepted6 (t m y : ℕ) :=
  ∃ q r : ℕ, Pair m q ∧ r < m ∧ r.Prime ∧ q ≠ r ∧ Mid m q ∧ q+r=y ∧ Strict6 t (m-r)

lemma pass6_ok (ht : t < (w+1)^82) (h : Pass6 m y w) : Accepted6 t m y := by
  obtain ⟨q,r,hq,hr,hr',hd,hc,he,hp,hs⟩ := h
  have hg (l : ℕ) (hl : Nat.Prime l) (hu : l ∣ m-r) : w+1 ≤ l :=
    lt_of_not_ge (fun hlt => hp.2 l (Nat.mem_primesLE.mpr ⟨hlt,hl⟩) hu)
  exact ⟨q,r,hq,hr,hr',hd,hc,he,hp.1,hs,
    fun p h₁ h₂ => ht.trans_le (Nat.pow_le_pow_left (hg p h₁ h₂) _)⟩

def weak6 (t u : ℕ) := (grid t).filter fun x =>
  Triple.box t u x.1 x.2 ∧ Clean x.1 x.2 ∧ ¬Accepted6 t x.1 x.2

lemma weak6_board (t u : ℕ) : Board t u (weak6 t u) := by
  intro x hx
  obtain ⟨_,hh,hg,_⟩ := mem_filter.mp hx
  exact ⟨hh,hg⟩

theorem weak6_bound (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 12*t →
      ((weak6 t u).card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  filter_upwards [select6 a,large_eventually] with t hh hl u hu hu'
  obtain ⟨z,b,k,R,w,h⟩ := hh
  refine board6 (weak6_board t u) ⟨h.h0.1,hu,hu'⟩ h hl ?_
  intro x hx he
  obtain ⟨_,hb,_,hn⟩ := mem_filter.mp hx
  exact hn (pass6_ok h.tw he)


def deficient6 (t : ℕ) := weak6 t (6*t) ∪ weak6 t (11*t)

theorem few_deficient6 (a : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((deficient6 t).card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [weak6_bound (a+1),he.eventually_ge_atTop 2] with t h hl
  change 2 ≤ log t at hl
  have hp : 0 < log t := by linarith
  have hu : ((deficient6 t).card:ℝ) ≤ (weak6 t (6*t)).card + ((weak6 t (11*t)).card:ℝ) :=
    by exact_mod_cast card_union_le _ _
  have h₁ := h (6*t) (by omega) (by omega)
  have h₂ := h (11*t) (by omega) (by omega)
  rw [pow_succ] at h₁ h₂
  apply le_of_mul_le_mul_right _ hp
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hu (show 0≤ (log t)^a*log t by positivity),
    mul_le_mul_of_nonneg_right hl (sq_nonneg (t:ℝ))]

theorem accepted_grid6 :
    ∀ᶠ t : ℕ in atTop, ∀ m y : ℕ, 16*t ≤ m → m ≤ 20*t → m ≤ 2*y+12 → 2*y ≤ 3*m+12 →
      Clean m y → (m,y)∉deficient6 t → Accepted6 t m y := by
  filter_upwards [eventually_ge_atTop 16] with t ht' m y hm hm' hy hy' hg hf
  have hi : (m,y)∈grid t := mem_product.mpr
    ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  by_contra hc
  rcases le_total y m with h|h
  · have hb : Triple.box t (6*t) m y := ⟨ht',hm,hm',hy,hy',Or.inl ⟨h,rfl⟩⟩
    exact hf (mem_union_left _ (mem_filter.mpr ⟨hi,hb,hg,hc⟩))
  have hb : Triple.box t (11*t) m y := ⟨ht',hm,hm',hy,hy',Or.inr ⟨h,rfl⟩⟩
  exact hf (mem_union_right _ (mem_filter.mpr ⟨hi,hb,hg,hc⟩))

def exceptions6 (t : ℕ) := cases14.biUnion fun a =>
  (tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficient6 t

lemma exceptions6_count {t : ℕ} (ht : 16 ≤ t) : (exceptions6 t).card ≤ 14*(deficient6 t).card := by
  have h (a : ℕ × ℕ) (_ : a∈cases14) :
      ((tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficient6 t).card ≤ (deficient6 t).card := by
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
    (tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficient6 t)).trans (sum_le_sum h)
  rw [sum_const,smul_eq_mul,show cases14.card=14 by unfold cases14; simp] at hh
  exact hh

theorem few_exceptions6 (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((exceptions6 t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [few_deficient6 (A+1),he.eventually_ge_atTop 14,
    eventually_ge_atTop 16] with t h hl ht
  change 14 ≤ log t at hl
  have hp : 0 < log t := by linarith
  have hm : ((exceptions6 t).card:ℝ) ≤ 14*(deficient6 t).card := by exact_mod_cast exceptions6_count ht
  rw [pow_succ] at h
  exact (mul_le_mul_of_nonneg_right hm (pow_nonneg hp.le A)).trans
    (by linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ ((deficient6 t).card:ℝ)*(log t)^A by positivity)])


theorem every_shift6 :
    ∀ᶠ t : ℕ in atTop, ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉exceptions6 t →
      ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
        ((2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*p+2*e+2*j-6)%3) → Accepted6 t (2*n+2*e) (4*p+2*e+2*j-6) := by
  filter_upwards [accepted_grid6,eventually_ge_atTop 16] with t h ht n p hn hn' hm hf e j he hj hg
  have hh := hm
  unfold Mid at hh
  have hx : (n,p) ∈ tested t := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨hn,hn'⟩,mem_range.mpr (by omega)⟩,hm⟩
  refine h _ _ (by omega) (by omega) (by omega) (by omega)
    ⟨by omega,by omega,hg⟩ ?_
  intro h₁
  exact hf (mem_biUnion.mpr ⟨(e,j),mem_product.mpr
    ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,mem_filter.mpr ⟨hx,h₁⟩⟩)

theorem within_two6 :
    ∀ᶠ t : ℕ in atTop, ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉exceptions6 t →
      ∀ e : ℕ, e ≤ 1 → ∃ y, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*n+2*e)%3=y%3 ∧ Accepted6 t (2*n+2*e) y := by
  filter_upwards [every_shift6,eventually_ge_atTop 16] with t h ht n p hn hn' hm hf e he
  let j := 4 - ((2*p+e+1+(2*n+2*e))%3)
  have hh := hm
  unfold Mid at hh
  have hg : (2*n+2*e)%3=(4*p+2*e+2*j-6)%3 := by unfold j; omega
  exact ⟨4*p+2*e+2*j-6,by unfold Nat.dist j; omega,hg,
    h n p hn hn' hm hf e j he (by unfold j; omega) (Or.inr hg)⟩


theorem relative6 (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((exceptions6 t).card:ℝ)*(log t)^A ≤ (actual t).card := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [few_exceptions6 (A+3),he.eventually_ge_atTop 256,actual_lower] with t h hl ht
  change 256 ≤ log t at hl
  have hp : 0 < log t := by linarith
  rw [pow_add] at h
  apply le_of_mul_le_mul_right _ (show 0 < 256*(log t)^2 by positivity)
  linarith [mul_le_mul_of_nonneg_right hl
    (show 0 ≤ ((exceptions6 t).card:ℝ)*(log t)^A*(log t)^2 by positivity)]


end
end Barycenter.Ladder
#print axioms Barycenter.Ladder.density_cut
#print axioms Barycenter.Ladder.next_step
#print axioms Barycenter.Ladder.compare
#print axioms Barycenter.Ladder.arithmetic
#print axioms Barycenter.Ladder.tally_score
#print axioms Barycenter.Ladder.scorer_lower6
#print axioms Barycenter.Ladder.tally6
#print axioms Barycenter.Ladder.row_cost6
#print axioms Barycenter.Ladder.select6
#print axioms Barycenter.Ladder.stage6
#print axioms Barycenter.Ladder.board6
#print axioms Barycenter.Ladder.weak6_bound
#print axioms Barycenter.Ladder.few_exceptions6
#print axioms Barycenter.Ladder.every_shift6
#print axioms Barycenter.Ladder.within_two6
#print axioms Barycenter.Ladder.relative6
