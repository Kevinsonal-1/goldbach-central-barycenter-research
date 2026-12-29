-- Three genuine primes and a fourth with at most five prime factors counted with multiplicity.
-- Partial result. Compile Fourth6 first.
import Fourth6

-- FiveLevels
namespace Barycenter.Five
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Ladder
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {z b k R E a t u w m y : ℕ} {P T S U : SetN} {F : Finset (ℕ × ℕ)}

lemma cut_sum5 {l : ℕ} (h : GoodBase b) (hb : b ≤ l) (hl : l ≤ z)
    (hs : Triple.pure T) (low : ∀ p∈T,l ≤ p) (hi : ∀ p∈T,p ≤ z)
    (hk : 3 ≤ k) (hh : z^k ≤ l^(k+1)) :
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

lemma log_control5 {x : ℝ} (h : 0 < x) (h' : x ≤ 4/3) :
    201/200*(c₀*(1/1000+log x)) ≤ log (100/99*x) := by
  have hx := Real.log_le_sub_one_of_pos h
  have hu := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 99/100)
  rw [show (99:ℝ)/100=(100/99:ℝ)⁻¹ by norm_num,Real.log_inv] at hu
  rw [Real.log_mul (by norm_num) h.ne']
  unfold c₀
  linarith

lemma density_cut5 (h : GoodBase b) (hs : Triple.pure T) (low : ∀ p∈T,b < p)
    (hi : ∀ p∈T,p ≤ z) (hk : 3 ≤ k) (hh : ∀ p∈T,z^k < p^(k+1)) :
    1 ≤ (100/99*(((k:ℝ)+1)/k)) * localDensity T := by
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hr : 1 ≤ ((k:ℝ)+1)/k := by rw [le_div_iff₀ (by positivity)];linarith
  by_cases hn : T.Nonempty
  · let l := T.min' hn
    have hl : l∈T := min'_mem T hn
    have hsum := cut_sum5 h (low _ hl).le (hi _ hl) hs (fun p hp => min'_le _ _ hp) hi hk (hh _ hl).le
    have hlog := log_control5 (by linarith : 0 < ((k:ℝ)+1)/k)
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

def eps5 (j : ℕ) : ℝ := if j ≤ 3 then 1 else if j = 4 then 45/100 else
  if j = 5 then 14/100 else if j = 6 then 35/1000 else 8/1000*(1/4)^(j-7)
lemma eps5_pos (j : ℕ) : 0 ≤ eps5 j := by unfold eps5;split_ifs <;> positivity

lemma eps5_tail (j : ℕ) (hj : 7 ≤ j) : eps5 (j+1) = eps5 j * (1/4) := by
  have he (r : ℕ) (hr : 7 ≤ r) : eps5 r = 8/1000*(1/4)^(r-7) := by
    unfold eps5;split_ifs <;> first | omega | rfl
  rw [he _ (by omega),he _ hj,show j+1-7=j-7+1 by omega,pow_succ,mul_assoc]

lemma recurrence5 (hk : 4 ≤ k) :
    100/99*(((k:ℝ)+1)/k)*(eps5 (k+1)+eps5 (k-1)) ≤ eps5 k+eps5 (k-1) := by
  by_cases he : k≤7
  · interval_cases k <;> norm_num [eps5]
  have hh : (8:ℝ) ≤ k := by exact_mod_cast (by omega : 8 ≤ k)
  have hl : 100/99*(((k:ℝ)+1)/k) ≤ 20/17 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have ha := eps5_tail k (by omega)
  have hb := eps5_tail (k-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hb
  exact (mul_le_mul_of_nonneg_right hl (add_nonneg (eps5_pos _) (eps5_pos _))).trans (by linarith)

variable (X Y : Mass)
def Budget5 (X Y : Mass) (E : ℕ) (S U : SetN) (k : ℕ) :=
  Weigh.err X Y S U ≤ remain X Y E S U + eps5 k * Y.val S U

lemma collect5 {k : ℕ} (h : Budget5 X Y E P U (k+1))
    (dis : Disjoint P T)
    (hstep : ∀ l∈T, ∀ V ⊆ P∪T, l∉V → Budget5 X Y E V (insert l U) (k-1)) :
    Weigh.err X Y (P∪T) U + eps5 (k-1)*Y.val (P∪T) U ≤
      remain X Y E (P∪T) U + (eps5 (k+1)+eps5 (k-1))*Y.val P U := by
  induction T using Finset.induction_on with
  | empty =>
    rw [union_empty]
    unfold Budget5 at h
    linarith
  | @insert l T hl ih =>
    have sub : P ∪ T ⊆ P∪insert l T := union_subset_union (Subset.refl _) (subset_insert _ _)
    have hn : l∉P∪T := fun hh => (mem_union.mp hh).elim
      (fun hp => disjoint_left.mp dis hp (mem_insert_self _ _)) hl
    have h₁ := ih (dis.mono_right (subset_insert _ _))
      (fun p hp V hv => hstep p (mem_insert_of_mem hp) V (hv.trans sub))
    have h₂ := hstep l (mem_insert_self _ _) (P∪T) sub hn
    unfold Budget5 at h₂
    rw [union_insert,rem_insert X Y hn,Y.split _ _ _ hn]
    linarith only [h₁,h₂,err_insert X Y (U:=U) hn]

lemma next_step5 (hk : 4 ≤ k) (h : Budget5 X Y E P U (k+1))
    (hy : Y.val P U ≤ 100/99*(((k:ℝ)+1)/k)*Y.val (P∪T) U)
    (dis : Disjoint P T)
    (hstep : ∀ l∈T, ∀ V ⊆ P∪T, l∉V → Budget5 X Y E V (insert l U) (k-1)) :
    Budget5 X Y E (P∪T) U k := by
  have hh := collect5 X Y h dis hstep
  have ha := mul_le_mul_of_nonneg_right (recurrence5 hk) (Y.pos (P∪T) U)
  have hb := mul_le_mul_of_nonneg_left hy (add_nonneg (eps5_pos (k+1)) (eps5_pos (k-1)))
  unfold Budget5
  linarith only [hh,ha,hb]

lemma initial5 (h : Budget5 X Y E P U 4)
    (hy : Y.val P U ≤ 100/99*((3+1)/3)*Y.val (P∪T) U) :
    Budget5 X Y E (P∪T) U 3 := by
  have he := X.mono (show P ⊆ P∪T from subset_union_left) U
  have hr := rem_mono X Y (D:=E) (show P ⊆ P∪T from subset_union_left) U
  unfold Budget5 Weigh.err at h ⊢
  norm_num [eps5,abs_le] at h ⊢
  constructor
  · linarith [X.pos (P∪T) U,rem_pos X Y E (P∪T) U]
  linarith [Y.pos (P∪T) U]

theorem ladder5 (X : Mass) (hb : GoodBase b) (hp : Triple.pure S)
    (hs : ∀ p∈S,b < p) (hu : Disjoint S U)
    (hk : 3 ≤ k) (he : modP U ≤ E) (hf : ∀ p∈S,modP U*p^k ≤ E) :
    Budget5 X (productM X) E S U k := by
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
      have hh : Budget5 X (productM X) E P U (k+1) := by
        refine ih P ⟨hP,fun h => hv (h hz)⟩ (fun p h => hp p (hP h)) (fun p h => hs p (hP h))
          (hu.mono_left hP) (by omega) he (fun p h => ?_)
        exact (Nat.mul_le_mul_left _ (mem_filter.mp h).2).trans (hf z hz)
      have hy := model_ratio X dis (show Disjoint (P∪T) U by rwa [eq])
        (density_cut5 hb (fun p h => hp p (hT h)) (fun p h => hs p (hT h))
          (fun p h => hi p (hT h)) hk (fun p h => lt_of_not_ge fun he =>
            (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hT h,he⟩)))
      rw [← eq]
      by_cases hk' : k=3
      · rw [hk'] at hh hy ⊢
        push_cast at hy
        exact initial5 X _ hh hy
      refine next_step5 X _ (by omega) hh hy dis ?_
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
    exact le_add_of_le_of_nonneg hh (mul_nonneg (eps5_pos _) ((productM X).pos _ _))

lemma compare5 (X : Mass) (hb : GoodBase b) (hp : Triple.pure S)
    (hs : ∀ p∈S,b < p) (hu : Disjoint S U)
    (hk : 3 ≤ k) (hw : 16 ≤ w) (hi : ∀ p∈S,p ≤ w) (hf : modP U*w^k ≤ E) :
    |X.val S U - X.val ∅ ∅*localDensity S/(modP U:ℝ)| ≤ remain X (productM X) E S U +
      eps5 k * (X.val ∅ ∅ * localDensity S/(modP U:ℝ)) := by
  have hh := ladder5 X hb hp hs hu hk ((Nat.le_mul_of_pos_right _ (by positivity)).trans hf)
    (fun p h => (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hi p h) _)).trans hf)
  simpa only [Budget5,Weigh.err,productM,productModel,ite_eq_left hu] using hh


end
end Barycenter.Five

-- FiveDensity
namespace Barycenter.Five
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Ladder
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {z b k R E a t u w m y : ℕ} {P T S U : SetN} {F : Finset (ℕ × ℕ)}

def eta (a : ℕ) : ℝ := if a=7 then 1 else 41/40*(7/(a:ℝ))
lemma eta_pos (a : ℕ) : 0 ≤ eta a := by unfold eta;split <;> positivity
lemma band_log (h : GoodBase w) {j : ℕ} (ha : 1 ≤ a) (hj : a ≤ j)
    (hp : Triple.pure T) (lo : ∀ p∈T,w^a ≤ p) (hi : ∀ p∈T,p ≤ w^j) :
    ∑ p∈T,1/(p:ℝ) ≤ c₀*(1/1000+log ((j:ℝ)/a)) := by
  have hw := h.1
  have hj' : 0 < j := by omega
  have hl : 0 < log w := by linarith [h.2.2]
  refine (recip_sum h (Nat.le_self_pow (by omega : a ≠ 0) w)
    (Nat.pow_le_pow_right (by omega) hj) hp lo hi).trans_eq ?_
  rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,
    Real.log_mul (by positivity) hl.ne',Real.log_mul (by positivity) hl.ne',
    Real.log_div (by positivity) (by positivity)]
  ring

lemma eta_log {x : ℝ} (h : 0 < x) (hh : x ≤ 7) :
    201/200*(c₀*(1/1000+log x)) ≤ log (41/40*x) := by
  have hx := Real.log_le_log h (hh.trans (by norm_num : (7:ℝ) ≤ 2^3))
  rw [Real.log_pow] at hx
  push_cast at hx
  have hu := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 40/41)
  rw [show (40:ℝ)/41=(41/40:ℝ)⁻¹ by norm_num,Real.log_inv] at hu
  rw [Real.log_mul (by norm_num) h.ne']
  unfold c₀
  linarith [Real.log_two_lt_d9]

lemma reduced_density (h : GoodBase w) (ha : 1 ≤ a) (ha' : a ≤ 7) (hs : Triple.pure T)
    (low : ∀ p∈T,w^a < p) (hi : ∀ p∈T,p ≤ w^7) : 1 ≤ eta a * localDensity T := by
  by_cases he : a=7
  · subst a
    have ht : T=∅ := eq_empty_of_forall_notMem fun p hp => (low p hp).not_ge (hi p hp)
    simp [ht,eta,localDensity]
  have hlo : 1000 ≤ w^a := h.1.trans (Nat.le_self_pow (by omega) _)
  have hsum := band_log h ha ha' hs (fun p hp => (low p hp).le) hi
  push_cast at hsum
  have hlog := eta_log (by positivity : 0 < 7/(a:ℝ))
    (by rw [div_le_iff₀ (by positivity)];linarith [show (1:ℝ) ≤ a by exact_mod_cast ha])
  have he' (p : ℕ) (hp : p∈T) :
      1 ≤ Real.exp (201/200*(1/(p:ℝ))) * (1-(p:ℝ)⁻¹) := by
    have ht : (1000:ℝ) < p := by exact_mod_cast hlo.trans_lt (low p hp)
    have hp' : 0 < (p:ℝ) := by linarith
    have hh' : 0 ≤ 1-(p:ℝ)⁻¹ := by rw [sub_nonneg,← one_div,div_le_iff₀ hp'];linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hh')
    field_simp
    linarith
  have hv := one_le_prod₀ he'
  rw [prod_mul_distrib,← Real.exp_sum,← mul_sum] at hv
  refine hv.trans (mul_le_mul_of_nonneg_right ?_ (real_density T))
  rw [eta,ite_eq_right he,← Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp]
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans hlog

lemma density_bound (h : GoodBase w) (ha : 1 ≤ a) (ha' : a ≤ 7)
    (hp : P ⊆ (w^7).primesLE) :
    localDensity (P ∩ (w^a).primesLE) ≤ eta a * localDensity P := by
  let Q := P ∩ (w^a).primesLE
  let T := P \ Q
  have hQ : Q ⊆ P := inter_subset_left
  have hd : Disjoint Q T := disjoint_sdiff
  have hp' (p : ℕ) (h : p∈T) := Nat.mem_primesLE.mp (hp (mem_sdiff.mp h).1)
  have hl (p : ℕ) (h : p∈T) : w^a < p := lt_of_not_ge fun he =>
    (mem_sdiff.mp h).2 (mem_inter.mpr ⟨(mem_sdiff.mp h).1,Nat.mem_primesLE.mpr ⟨he,(hp' p h).2⟩⟩)
  have hh := reduced_density h ha ha' (fun p h => (hp' p h).2) hl (fun p h => (hp' p h).1)
  have he : localDensity P = localDensity Q * localDensity T := by
    rw [← show localDensity (Q∪T) = localDensity Q * localDensity T from prod_union hd,
      show Q∪T=P from union_sdiff_of_subset hQ]
  rw [he]
  change localDensity Q ≤ _
  linarith only [mul_le_mul_of_nonneg_left hh (real_density Q)]

end
end Barycenter.Five

-- FiveSlice
namespace Barycenter.Five
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Ladder
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {z b k R E a t u w m y : ℕ} {P T S U : SetN} {F : Finset (ℕ × ℕ)}

def penalty (w p : ℕ) := 68 - Nat.log w (p-1)
def chunks (w j : ℕ) := (w^j).primesLE \ (w^7).primesLE
def band5 (w : ℕ) := chunks w 68
def slice5 (w j : ℕ) := (w^(j+1)).primesLE \ (w^j).primesLE
variable {j p : ℕ}
lemma band_info5 (h : p∈band5 w) : p.Prime ∧ w^7 < p ∧ p ≤ w^68 := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
  obtain ⟨h₃,h₄⟩ := Nat.mem_primesLE.mp h₁
  exact ⟨h₄,lt_of_not_ge (fun he => h₂ (Nat.mem_primesLE.mpr ⟨he,h₄⟩)),h₃⟩

lemma slice_info (h : p∈slice5 w j) : p.Prime ∧ w^j < p ∧ p ≤ w^(j+1) := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
  obtain ⟨h₃,h₄⟩ := Nat.mem_primesLE.mp h₁
  exact ⟨h₄,lt_of_not_ge (fun he => h₂ (Nat.mem_primesLE.mpr ⟨he,h₄⟩)),h₃⟩

lemma penalty_eq (hw : 1 < w) (h : p∈slice5 w j) : penalty w p = 68-j := by
  obtain ⟨hp,hl,hu⟩ := slice_info h
  have hn : p-1 ≠ 0 := by have := hp.one_lt;omega
  have hl' := (Nat.le_log_iff_pow_le hw hn).mpr (by omega : w^j ≤ p-1)
  have hu' := (Nat.log_lt_iff_lt_pow hw hn).mpr (by omega : p-1 < w^(j+1))
  unfold penalty
  omega

lemma slice_sum (h : GoodBase w) (hj : 7 ≤ j) :
    ∑ p∈slice5 w j,1/(p:ℝ) ≤ c₀*(1/1000+1/(j:ℝ)) := by
  refine (band_log (a:=j) (j:=j+1) (T:=slice5 w j) h (by omega) (by omega)
    (fun _ h => (slice_info h).1) (fun _ h => (slice_info h).2.1.le)
    (fun _ h => (slice_info h).2.2)).trans ?_
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < ((j:ℝ)+1)/j)
  push_cast
  have hf : ((j:ℝ)+1)/j-1 = 1/(j:ℝ) := by field_simp;ring
  exact mul_le_mul_of_nonneg_left (add_le_add_right (he.trans_eq hf) _) (by unfold c₀;norm_num)

lemma slice_union (hw : 0<w) (hj : 7 ≤ j) : chunks w j ∪ slice5 w j = chunks w (j+1) ∧
    Disjoint (chunks w j) (slice5 w j) := by
  have h₁ := Nat.primesLE_mono (Nat.pow_le_pow_right hw hj)
  have h₂ := Nat.primesLE_mono (Nat.pow_le_pow_right hw (Nat.le_succ j))
  unfold chunks slice5
  constructor
  · ext p
    rw [mem_union]
    have hh : p∈(w^7).primesLE → p∈(w^j).primesLE := fun h => h₁ h
    have he : p∈(w^j).primesLE → p∈(w^(j+1)).primesLE := fun h => h₂ h
    constructor
    · rintro (h|h)
      · obtain ⟨ha,hb⟩ := mem_sdiff.mp h
        exact mem_sdiff.mpr ⟨he ha,hb⟩
      obtain ⟨ha,hb⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨ha,fun h => hb (hh h)⟩
    intro h
    obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    by_cases hx : p ∈ (w^j).primesLE
    · exact Or.inl (mem_sdiff.mpr ⟨hx,hb⟩)
    exact Or.inr (mem_sdiff.mpr ⟨ha,hx⟩)
  exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_sdiff.mp h).1

def fee (j a k : ℕ) : ℝ := ((68-j:ℕ):ℝ)*(1+eps5 k)*eta a*(c₀*(1/1000+1/(j:ℝ)))
def step_cost (w : ℕ) (f : ℕ → ℝ) (L : ℝ) := ∀ j a k : ℕ,
  7 ≤ j → j < 68 → 1 ≤ a → a ≤ 7 → 3 ≤ k → j+1+a*k ≤ 71 →
  ∑ p∈slice5 w j,f p ≤ fee j a k * L
def paid (w : ℕ) (f : ℕ → ℝ) (L : ℝ) (j c : ℕ) :=
  ∑ p∈chunks w j,f p ≤ ((c:ℝ)/1000)*L
variable {L : ℝ} {f : ℕ → ℝ}

lemma advance5 (hw : 0<w) (hl : 0≤L) (hf : step_cost w f L) {c d : ℕ}
    (h : paid w f L j c) (a k : ℕ)
    (hj : 7 ≤ j) (hj' : j < 68) (ha : 1 ≤ a) (ha' : a ≤ 7) (hk : 3 ≤ k) (ht : j+1+a*k ≤ 71)
    (hh : fee j a k ≤ (d:ℝ)/1000) :
    paid w f L (j+1) (c+d) := by
  obtain ⟨he,hd⟩ := slice_union hw hj
  unfold paid at *
  rw [← he,sum_union hd,Nat.cast_add,add_div,add_mul]
  exact add_le_add h ((hf j a k hj hj' ha ha' hk ht).trans (mul_le_mul_of_nonneg_right hh hl))

end
end Barycenter.Five

-- FiveTable
namespace Barycenter.Five
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Ladder
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {z b k R E a t u w m y : ℕ} {P T S U : SetN} {F : Finset (ℕ × ℕ)}

set_option maxRecDepth 5000
set_option maxHeartbeats 12000000
lemma table (hw : 0<w) {L : ℝ} (hl : 0≤L) {f : ℕ → ℝ} (hf : step_cost w f L) :
    ∑ p∈band5 w,f p ≤ (114610/1000)*L := by
  have h7 : paid w f L 7 0 := by simp [paid,chunks]
  have h8 : paid w f L 8 8789 := advance5 (d:=8789) hw hl hf h7 7 9
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h9 : paid w f L 9 16372 := advance5 (d:=7583) hw hl hf h8 7 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h10 : paid w f L 10 23007 := advance5 (d:=6635) hw hl hf h9 7 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h11 : paid w f L 11 28883 := advance5 (d:=5876) hw hl hf h10 7 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h12 : paid w f L 12 34138 := advance5 (d:=5255) hw hl hf h11 7 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h13 : paid w f L 13 38875 := advance5 (d:=4737) hw hl hf h12 7 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h14 : paid w f L 14 43174 := advance5 (d:=4299) hw hl hf h13 7 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h15 : paid w f L 15 47097 := advance5 (d:=3923) hw hl hf h14 7 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h16 : paid w f L 16 50716 := advance5 (d:=3619) hw hl hf h15 7 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h17 : paid w f L 17 54048 := advance5 (d:=3332) hw hl hf h16 7 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h18 : paid w f L 18 57127 := advance5 (d:=3079) hw hl hf h17 7 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h19 : paid w f L 19 59981 := advance5 (d:=2854) hw hl hf h18 7 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h20 : paid w f L 20 62633 := advance5 (d:=2652) hw hl hf h19 7 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h21 : paid w f L 21 65104 := advance5 (d:=2471) hw hl hf h20 7 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h22 : paid w f L 22 67410 := advance5 (d:=2306) hw hl hf h21 7 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h23 : paid w f L 23 69624 := advance5 (d:=2214) hw hl hf h22 7 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h24 : paid w f L 24 71698 := advance5 (d:=2074) hw hl hf h23 7 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h25 : paid w f L 25 73643 := advance5 (d:=1945) hw hl hf h24 7 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h26 : paid w f L 26 75470 := advance5 (d:=1827) hw hl hf h25 7 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h27 : paid w f L 27 77188 := advance5 (d:=1718) hw hl hf h26 7 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h28 : paid w f L 28 78804 := advance5 (d:=1616) hw hl hf h27 7 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h29 : paid w f L 29 80326 := advance5 (d:=1522) hw hl hf h28 7 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h30 : paid w f L 30 81906 := advance5 (d:=1580) hw hl hf h29 7 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h31 : paid w f L 31 83395 := advance5 (d:=1489) hw hl hf h30 7 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h32 : paid w f L 32 84800 := advance5 (d:=1405) hw hl hf h31 7 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h33 : paid w f L 33 86125 := advance5 (d:=1325) hw hl hf h32 7 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h34 : paid w f L 34 87376 := advance5 (d:=1251) hw hl hf h33 7 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h35 : paid w f L 35 88556 := advance5 (d:=1180) hw hl hf h34 7 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h36 : paid w f L 36 89670 := advance5 (d:=1114) hw hl hf h35 7 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h37 : paid w f L 37 90927 := advance5 (d:=1257) hw hl hf h36 6 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h38 : paid w f L 38 92113 := advance5 (d:=1186) hw hl hf h37 6 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h39 : paid w f L 39 93232 := advance5 (d:=1119) hw hl hf h38 6 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h40 : paid w f L 40 94287 := advance5 (d:=1055) hw hl hf h39 6 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h41 : paid w f L 41 95281 := advance5 (d:=994) hw hl hf h40 6 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h42 : paid w f L 42 96277 := advance5 (d:=996) hw hl hf h41 7 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h43 : paid w f L 43 97214 := advance5 (d:=937) hw hl hf h42 7 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h44 : paid w f L 44 98207 := advance5 (d:=993) hw hl hf h43 5 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h45 : paid w f L 45 99140 := advance5 (d:=933) hw hl hf h44 5 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h46 : paid w f L 46 100015 := advance5 (d:=875) hw hl hf h45 5 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h47 : paid w f L 47 100884 := advance5 (d:=869) hw hl hf h46 6 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h48 : paid w f L 48 101821 := advance5 (d:=937) hw hl hf h47 7 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h49 : paid w f L 49 102696 := advance5 (d:=875) hw hl hf h48 7 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h50 : paid w f L 50 103511 := advance5 (d:=815) hw hl hf h49 7 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h51 : paid w f L 51 104285 := advance5 (d:=774) hw hl hf h50 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h52 : paid w f L 52 105124 := advance5 (d:=839) hw hl hf h51 6 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h53 : paid w f L 53 105899 := advance5 (d:=775) hw hl hf h52 6 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h54 : paid w f L 54 106675 := advance5 (d:=776) hw hl hf h53 4 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h55 : paid w f L 55 107387 := advance5 (d:=712) hw hl hf h54 4 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h56 : paid w f L 56 108068 := advance5 (d:=681) hw hl hf h55 3 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h57 : paid w f L 57 108854 := advance5 (d:=786) hw hl hf h56 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h58 : paid w f L 58 109563 := advance5 (d:=709) hw hl hf h57 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h59 : paid w f L 59 110197 := advance5 (d:=634) hw hl hf h58 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h60 : paid w f L 60 110859 := advance5 (d:=662) hw hl hf h59 2 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h61 : paid w f L 61 111438 := advance5 (d:=579) hw hl hf h60 2 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h62 : paid w f L 62 112021 := advance5 (d:=583) hw hl hf h61 3 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h63 : paid w f L 63 112557 := advance5 (d:=536) hw hl hf h62 2 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h64 : paid w f L 64 113163 := advance5 (d:=606) hw hl hf h63 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h65 : paid w f L 65 113641 := advance5 (d:=478) hw hl hf h64 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h66 : paid w f L 66 114044 := advance5 (d:=403) hw hl hf h65 1 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h67 : paid w f L 67 114381 := advance5 (d:=337) hw hl hf h66 1 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  have h68 : paid w f L 68 114610 := advance5 (d:=229) hw hl hf h67 1 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num [fee,eps5,eta,c₀])
  norm_num [paid] at h68
  unfold band5
  norm_num
  exact h68
end
end Barycenter.Five

-- FiveDebit
namespace Barycenter.Five
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Ladder
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {z b k R E a t u w m y : ℕ} {P T S U : SetN} {F : Finset (ℕ × ℕ)}

variable {j p : ℕ}
def debit (X : Mass) (P : SetN) (w E p : ℕ) :=
  (penalty w p:ℝ)*(X.val P {p}-remain X (productM X) E P {p})

lemma single (X : Mass) (hb : GoodBase b) (h : GoodBase w)
    (hP : P ⊆ (w^7).primesLE) (hlo : ∀ i∈P,b < i) (he : w^71 ≤ E)
    (hj : 7 ≤ j) (ha : 1 ≤ a) (ha' : a ≤ 7) (hk : 3 ≤ k)
    (ht : j+1+a*k ≤ 71) (hp : p∈slice5 w j) :
    X.val P {p} - remain X (productM X) E P {p} ≤
      (1+eps5 k)*eta a*(X.val ∅ ∅*localDensity P)*(1/(p:ℝ)) := by
  let Q := P ∩ (w^a).primesLE
  have hQ : Q ⊆ P := inter_subset_left
  have hq (l : ℕ) (hh : l∈Q) := Nat.mem_primesLE.mp (mem_inter.mp hh).2
  have hw := h.1
  obtain ⟨_,hp₁,hp₂⟩ := slice_info hp
  have hw' : 16 ≤ w^a := (by omega : 16≤w).trans (Nat.le_self_pow (by omega) _)
  have hd : Disjoint Q {p} := disjoint_singleton_right.mpr fun hh =>
    hp₁.not_ge ((hq p hh).1.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hm : modP {p}*(w^a)^k ≤ E := by
    rw [show modP {p}=p by simp [modP],← pow_mul]
    exact (Nat.mul_le_mul_right _ hp₂).trans
      (by rw [← pow_add];exact (Nat.pow_le_pow_right (by omega) ht).trans he)
  have hu := compare5 X hb (fun l h => (hq l h).2) (fun l h => hlo l (hQ h))
    hd hk hw' (fun l h => (hq l h).1) hm
  rw [show modP {p}=p by simp [modP]] at hu
  have hh : X.val P {p} - remain X (productM X) E P {p} ≤
      (1+eps5 k)*(X.val ∅ ∅*localDensity Q/(p:ℝ)) := by
    linarith only [(abs_le.mp hu).2,X.mono hQ {p},rem_mono X (productM X) (D:=E) hQ {p}]
  have hn := eps5_pos k
  have hc := mul_le_mul_of_nonneg_left (density_bound h ha ha' hP) (X.pos ∅ ∅)
  refine hh.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc (Nat.cast_nonneg p))
    (by positivity : 0 ≤ 1+eps5 k)).trans_eq ?_)
  ring

lemma debit_cost (X : Mass) (hb : GoodBase b) (h : GoodBase w)
    (hP : P ⊆ (w^7).primesLE) (hlo : ∀ i∈P,b < i) (he : w^71 ≤ E) :
    step_cost w (debit X P w E) (X.val ∅ ∅ *localDensity P) := by
  intro j a k hj _ ha ha' hk ht
  have hw := h.1
  have hu (p : ℕ) (hp : p∈slice5 w j) :
      debit X P w E p ≤
        ((68-j:ℕ):ℝ)*(1+eps5 k)*eta a*(X.val ∅ ∅*localDensity P)*(1/(p:ℝ)) := by
    rw [debit,penalty_eq (by omega) hp]
    refine (mul_le_mul_of_nonneg_left (single X hb h hP hlo he hj ha ha' hk ht hp)
      (Nat.cast_nonneg _)).trans_eq ?_
    ring
  have hh := sum_le_sum hu
  rw [← mul_sum] at hh
  have hL := mul_nonneg (X.pos ∅ ∅) (real_density P)
  have hn := eps5_pos k
  have hm := eta_pos a
  unfold fee
  rw [mul_right_comm _ _ (X.val ∅ ∅ * localDensity P)]
  exact hh.trans (mul_le_mul_of_nonneg_left (slice_sum h hj) (by positivity))

end
end Barycenter.Five

-- FiveScore
namespace Barycenter.Five
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Ladder
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {z b k R E a t u w m y : ℕ} {P T S U : SetN} {F : Finset (ℕ × ℕ)}

def scorer5 (X : Mass) (P : SetN) (w : ℕ) :=
  116*X.val P ∅ - ∑ p∈band5 w,(penalty w p:ℝ)*X.val P {p}

lemma scorer_lower5 (X : Mass) (hP : P ⊆ (w^7).primesLE) (hlo : ∀ i∈P,b < i)
    (hb : GoodBase b) (hw' : GoodBase w) (he : w^71 ≤ E) :
    X.val ∅ ∅/(1080*(log (w^7:ℕ))^4) ≤ scorer5 X P w + 184*errTotal X (P∪band5 w) E := by
  have hb' := hb.1
  have hw₀ := hw'.1
  have hw : 16 ≤ w^7 := (by omega : 16 ≤ w).trans (Nat.le_self_pow (by decide) _)
  let Y := productM X
  let D := P∪band5 w
  let L := X.val ∅ ∅ * localDensity P
  have hL : 0 ≤ L := mul_nonneg (X.pos ∅ ∅) (real_density P)
  have hp : Triple.pure P := fun i hi => (Nat.mem_primesLE.mp (hP hi)).2
  have hi (i : ℕ) (hi : i∈P) := (Nat.mem_primesLE.mp (hP hi)).1
  have hd : Disjoint P (band5 w) := disjoint_left.mpr fun i h h' => (band_info5 h').2.1.not_ge (hi i h)
  have hh := table (by omega : 0 < w) hL (debit_cost X hb hw' hP hlo he)
  simp only [debit,mul_sub,sum_sub_distrib] at hh
  have hv : ∑ p∈band5 w,(penalty w p:ℝ)*remain X Y E P {p} ≤ 68*remain X Y E D ∅ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (bundled X Y E hd) (by norm_num))
    rw [mul_sum]
    exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show penalty w p ≤ 68 from Nat.sub_le _ _)) (rem_pos X Y _ _ _)
  have hm₀ := compare5 (E:=E) (k:=10) X hb hp hlo (disjoint_empty_right _) (by decide) hw hi (by
    rw [show modP ∅=1 from prod_empty,one_mul,← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by decide : 7*10 ≤ 71)).trans he)
  rw [modP,prod_empty,Nat.cast_one,div_one] at hm₀
  change |X.val P ∅ - L| ≤ remain X Y E P ∅ + eps5 10 * L at hm₀
  have he₀ := rem_mono X Y (D:=E) (show P ⊆ D from subset_union_left) ∅
  have hlower : 1/(27*(log (w^7:ℕ))^4) ≤ localDensity P := by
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
  have hmain : X.val ∅ ∅/(1080*(log (w^7:ℕ))^4) ≤ L/40 := by
    unfold L
    rw [show X.val ∅ ∅/(1080*(log (w^7:ℕ))^4) = (X.val ∅ ∅*(1/(27*(log (w^7:ℕ))^4)))/40 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlower (X.pos ∅ ∅)) (by norm_num)


  unfold scorer5
  change _ ≤ _ + 184*remain X Y E D ∅
  have ha : eps5 10=1/8000 := by norm_num [eps5]
  rw [ha] at hm₀
  linarith only [hmain,hh,hv,(abs_le.mp hm₀).1,he₀,hL]

end
end Barycenter.Five

-- FiveTally
namespace Barycenter.Five
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Eight Ladder
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

lemma squares5 (hw : 16 ≤ w) : ∑ l∈band5 w,1/((l:ℝ)*l) ≤ 1/(w:ℝ) := by
  let v := w/2*2
  have hv : 14 ≤ v := by unfold v; omega
  have hs := Sifting.square_sum (band5 w) hv (by unfold v;omega)
    (fun _ hi => (band_info5 hi).1) (fun i hi => by
      have := (Nat.le_self_pow (by decide : (7:ℕ) ≠ 0) w).trans_lt (band_info5 hi).2.1
      unfold v;omega)
  rw [← Rat.cast_le (K:=ℝ)] at hs
  push_cast at hs
  refine hs.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
  exact_mod_cast (show w≤2*v by unfold v;omega)






variable {N H : ℕ} {J : Plane N H} {X Y Z : ℝ}
lemma square_cost5 (h : Bound J X Y Z) (hw : 16 ≤ w) :
    ∑ l∈band5 w, J.raw.val ∅ {l*l} ≤ 3*(N:ℝ)^3*(X*Y*Z)/(w:ℝ) := by
  have hp : 0 ≤ X*Y*Z := mul_nonneg (mul_nonneg h.x h.y) h.z
  refine (sum_le_sum (fun l hl => force_d h (Nat.mul_pos (band_info5 hl).1.pos
    (band_info5 hl).1.pos))).trans ?_
  simp only [Nat.cast_mul]
  simpa only [mul_sum,← mul_div_assoc,mul_one] using
    mul_le_mul_of_nonneg_left (squares5 hw) (show 0 ≤ 3*(N:ℝ)^3*(X*Y*Z) by positivity)

def marks5 (w u : ℕ) := (band5 w).filter fun p => p ∣ u

lemma tally5 (hw : 1 < w) (hu : Rough (w^7).primesLE u) (ht : u < w^292)
    (few : ∑ p∈marks5 w u,penalty w p < 116) (sqfree : ∀ l∈band5 w,¬l*l ∣ u) :
    u.primeFactorsList.length ≤ 5 := by
  have hu' := hu.1
  let Y := w^68
  let xs := u.primeFactorsList
  let sm := xs.filter (fun v => decide (v ≤ Y))
  let lg := xs.filter (fun v => decide (Y < v))
  have split : sm.length+lg.length = u.primeFactorsList.length := list_partition xs Y

  have hband (l : ℕ) (hl : l∈sm) : l∈band5 w := by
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
  have sub : sm.toFinset ⊆ marks5 w u := by
    intro l h
    have hl := List.mem_toFinset.mp h
    exact mem_filter.mpr ⟨hband l hl,Nat.dvd_of_mem_primeFactorsList (List.mem_filter.mp hl).1⟩
  have hc : (sm.map (penalty w)).sum < 116 := by
    rw [← List.sum_toFinset _ nd]
    exact (sum_le_sum_of_subset sub).trans_lt few
  have bound (p : ℕ) (hp : 1 < p) : w^68 ≤ p*w^(penalty w p) := by
    have hu := Nat.pow_log_le_self w (show p-1 ≠ 0 by omega)
    refine le_trans ?_ (Nat.mul_le_mul_right _ (hu.trans (Nat.sub_le p 1)))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by unfold penalty;omega)
  have big (ys : List ℕ) (hy : ∀ l∈ys,1 < l) :
      w^(68*ys.length) ≤ ys.prod*w^((ys.filter (fun v => decide (v ≤ Y))).map (penalty w)).sum := by
    induction ys with
    | nil => simp
    | cons l ys ih =>
      have hi := ih (fun i h => hy i (by simp [h]))
      have hl := bound l (hy l (by simp))
      rw [List.length_cons,List.prod_cons,mul_add,mul_one,pow_add]
      refine (Nat.mul_le_mul hi hl).trans_eq ?_
      by_cases hh : l ≤ Y
      · simp only [List.filter_cons,decide_eq_true hh,ite_true,List.map_cons,List.sum_cons,pow_add]
        ring
      have hn : penalty w l = 0 := Nat.sub_eq_zero_of_le
        ((Nat.le_log_iff_pow_le hw (by have := hy l (by simp);omega)).mpr (by unfold Y at hh;omega))
      simp only [List.filter_cons,decide_eq_false hh,Bool.false_eq_true,ite_false,hn,pow_zero,mul_one]
      ring
  have hv := big xs (fun _ h => (Nat.prime_of_mem_primeFactorsList h).one_lt)
  change w^(68*u.primeFactorsList.length) ≤ u.primeFactorsList.prod*w^(sm.map (penalty w)).sum at hv
  rw [Nat.prod_primeFactorsList (by omega)] at hv
  by_contra! hn
  have ht' := hv.trans_lt (Nat.mul_lt_mul_of_pos_right ht (by positivity))
  rw [← pow_add] at ht'
  exact ht'.not_ge (Nat.pow_le_pow_right (by omega) (by omega))

end
end Barycenter.Five

-- FiveRow
namespace Barycenter.Five
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Ladder
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {z b k R E a t u w m y : ℕ} {P T S U : SetN} {F : Finset (ℕ × ℕ)}

def Pass5 (m y w : ℕ) :=
  ∃ q r : ℕ, Pair m q ∧ r < m ∧ r.Prime ∧ q ≠ r ∧ Mid m q ∧ q+r=y ∧
    Rough (w^7).primesLE (m-r) ∧ (m-r).primeFactorsList.length ≤ 5

lemma defective5 {i : ℕ} (h : Triple.box t u m y) (hi : i∈Triple.segment t u)
    (hw : 16 ≤ w) (ht : 20*t < w^292) (hn : ¬Pass5 m y w)
    (he : i≠y/2) (hf : trueW z m y i ≠ 0) (hh : validHit y (m+i) (w^7).primesLE ∅) :
    (116:ℝ) ≤ (∑ l∈band5 w,(penalty w l:ℝ)*test (validHit y (m+i) (w^7).primesLE {l})) +
      116*(∑ l∈band5 w,test (validHit y (m+i) ∅ {l*l})) := by
  obtain ⟨_,hm,hy,hc,_,_,hr,hl⟩ := inside h hi
  have hd (p : ℕ) (hp : p ∣ m-(y-i)) : m+i ≡ y [MOD p] := by
    exact ((Nat.modEq_iff_dvd' (by omega : y ≤ m+i)).mpr
      (by rwa [show m+i-y=m-(y-i) by omega])).symm
  by_cases sq : ∃ l∈band5 w, l*l ∣ m-(y-i)
  · obtain ⟨l,h₁,h₂⟩ := sq
    have hs : validHit y (m+i) ∅ {l*l} := by simp [validHit,hd _ h₂]
    refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (test_pos _)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum
      (f:=fun p => test (validHit y (m+i) ∅ {p*p})) (fun _ _ => test_pos _) h₁) (by norm_num : (0:ℝ)≤116))
    rw [test,ite_eq_left hs,mul_one]
  push Not at sq
  have hfew : 116 ≤ ∑ l∈marks5 w (m-(y-i)),penalty w l := by
    by_contra! hg
    apply hn
    unfold trueW at hf
    obtain ⟨ha,h₃⟩ := mul_ne_zero_iff.mp hf
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ha
    have hrw : Rough (w^7).primesLE (m-(y-i)) := ⟨hl,fun p hp hv => hh.1 p hp (hd p hv)⟩
    exact ⟨i,y-i,⟨hm,prime_of_weight (norm_ne_zero_iff.mp h₁),
      prime_of_weight (norm_ne_zero_iff.mp h₂)⟩,hr,prime_of_weight (norm_ne_zero_iff.mp h₃),
        by omega,hc,by omega,hrw,tally5 (by omega) hrw
          (((Nat.sub_le _ _).trans h.2.2.1).trans_lt ht) (by omega) sq⟩
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => test_pos _))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show marks5 w (m-(y-i)) ⊆ band5 w from filter_subset _ _) (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (test_pos _)))
  rw [sum_congr (g:=fun l => (penalty w l:ℝ)) rfl (fun l h₁ => ?_)]
  · exact_mod_cast hfew
  have hs : validHit y (m+i) (w^7).primesLE {l} :=
    ⟨hh.1,by simp [hd _ (mem_filter.mp h₁).2]⟩
  rw [test,ite_eq_left hs,mul_one]


lemma row_cost5 (h : Triple.box t u m y) (hw : 16 ≤ w) (ht : 20*t < w^292)
    (hn : ¬Pass5 m y w) (z : ℕ) :
    116*(trueMass u t m y z).val (w^7).primesLE ∅ ≤
      116*scaleFactor t + (∑ l∈band5 w,(penalty w l:ℝ)*(trueMass u t m y z).val (w^7).primesLE {l}) +
      116*(∑ l∈band5 w,(trueMass u t m y z).val ∅ {l*l}) := by
  have hp := log_nonneg (by exact_mod_cast (show 1 ≤ t by have := h.1;omega) : (1:ℝ) ≤ t)
  have hn' : 0 ≤ scaleFactor t := by unfold scaleFactor;positivity
  have hd : (∑ i∈Triple.segment t u,if i=y/2 then 116*scaleFactor t else 0) ≤ 116*scaleFactor t := by
    rw [sum_ite_eq']
    split <;> first | exact le_rfl | positivity
  refine le_trans ?_ (add_le_add_left (add_le_add_left hd _) _)
  simp only [trueMass,measured,empty_union]
  conv_rhs =>
    lhs
    rhs
    simp only [mul_sum]
    rw [sum_comm]
  conv_rhs =>
    rhs
    rhs
    rw [sum_comm]
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have swap (l : ℕ) (x : ℝ) : (penalty w l:ℝ)*(trueW z m y i*x) =
      trueW z m y i*((penalty w l:ℝ)*x) := mul_left_comm _ _ _
  simp only [swap]
  rw [← mul_sum,← mul_sum]
  have hh' : 0 ≤ trueW z m y i := by unfold trueW;positivity
  have ht' (S : SetN) (f : ℕ → ℕ) : 0 ≤ trueW z m y i *
      ∑ l∈band5 w,test (validHit y (m+i) S {f l}) :=
    mul_nonneg hh' (sum_nonneg fun _ _ => test_pos _)
  have ha : 0 ≤ trueW z m y i * ∑ l∈band5 w,(penalty w l:ℝ)*test (validHit y (m+i) (w^7).primesLE {l}) :=
    mul_nonneg hh' (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (test_pos _))
  have hb := mul_nonneg (show (0:ℝ) ≤ 116 by norm_num) (ht' ∅ (fun l => l*l))
  by_cases hh : validHit y (m+i) (w^7).primesLE ∅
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
      rw [zero_add,mul_comm 116,← mul_assoc 116, mul_comm 116 (trueW _ _ _ _),mul_assoc,← mul_add]
      exact mul_le_mul_of_nonneg_left (defective5 h hi hw ht hn he hf hh) hh'
  rw [test,ite_eq_right hh,mul_zero,mul_zero]
  exact add_nonneg (add_nonneg (by split <;> positivity) ha) hb

end
end Barycenter.Five

-- FiveChoice
namespace Barycenter.Five
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Eight Ladder
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a A : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

structure Stages5 (t z b k R w A : ℕ) : Prop where
  h0 : ready t A z
  h1 : 16 ≤ b
  h2 : b ≤ z
  h3 : b ≤ w
  h4 : w ≤ R
  h5 : b^130*z^89 ≤ t
  h6 : b^k*w^71 ≤ R
  h7 : 6000*b*R^4 ≤ edgeN t

lemma first_stage5 (h : Board t u F) (hw : window t u) (hs : Stages5 t z b k R w A) :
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

structure Better5 (t a z b k R w : ℕ) : Prop extends Stages5 t z b k R w (K a) where
  lb : (log t)^(B a) ≤ (b:ℝ)
  ub : ((b^130:ℕ):ℝ) ≤ (log t)^(J a)
  tailb : tail b k ≤ 1/(b:ℝ)
  rt : R ≤ t
  tw : t < (w^7+1)^42

  cap : 20*t < w^292
  frm : From w
  ln : 1000 ≤ log w
  hb : 1000 ≤ b
  fb : From b
  lb' : 1000 ≤ log b

lemma choose5 (W : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ w : ℕ, W ≤ w ∧ 6000 ≤ w ∧ w^290 ≤ t ∧ t < (w+1)^290 := by
  let V := max W 6000
  filter_upwards [eventually_ge_atTop (V^290)] with t ht
  rcases select_level t 290 (by decide) with h|⟨w,_,hw,hw'⟩
  · exact False.elim (h.not_ge ((Nat.pow_le_pow_left
      (by unfold V;omega : 8 ≤ V) 290).trans ht))
  have hv : V ≤ w := by
    by_contra! hh
    exact hw'.not_ge ((Nat.pow_le_pow_left hh 290).trans ht)
  exact ⟨w,(le_max_left _ _).trans hv,(le_max_right _ _).trans hv,hw,hw'⟩


lemma select5 (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ z b k R w : ℕ, Better5 t a z b k R w := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨W,hW⟩ := eventually_atTop.mp ((level_exists (B a)).and ((hg.eventually_ge_atTop 1000).and
    (eventually_from.and (eventually_ge_atTop (2^290)))))
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (1000:ℕ)).and
    (eventually_from.and (hg.eventually_ge_atTop 1000)))
  filter_upwards [first_level a,choose5 W,hg.eventually_ge_atTop (B₀:ℝ)] with t h₁ h₂ h₃
  change (B₀:ℝ) ≤ log t at h₃
  obtain ⟨z,k',hz,hr⟩ := h₁
  obtain ⟨w,hw,hw',hs,ht⟩ := h₂
  obtain ⟨⟨b,k,hb⟩,hl,hf,hbig⟩ := hW w hw
  have h := hb w le_rfl (by omega)
  change 1000 ≤ log w at hl
  have hl' := hr.2.1
  have hlog : 1 ≤ log t := by linarith only [hl']
  have hp : 1 ≤ log w := by linarith only [hl]
  have hw₁ : w^72 ≤ t := (Nat.pow_le_pow_right (by omega) (by decide : 72≤290)).trans hs
  have hw₂ : w ≤ w^72 := Nat.le_self_pow (by decide) _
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
  have hc : 20*t < w^292 := by exact cap_aux8 hw' hbig ht
  have hm : b^k*w^71 ≤ w^72 := by
    exact (Nat.mul_le_mul_right _ hb₅).trans_eq (pow_succ' w 71).symm
  have hz' := hz.1
  have hlow : (log t)^(B a) ≤ (b:ℝ) := (pow_le_pow_left₀ (by linarith only [hlog]) hx (B a)).trans
      (by rw [← pow_mul];exact (pow_le_pow_right₀ hp (by omega : 2*B a ≤ 2*(B a+6))).trans h.2.2.1)
  have he := pow_le_pow_right₀ hlog (by unfold B;omega : 1 ≤ B a)
  rw [pow_one] at he
  obtain ⟨hb',hf',hlb'⟩ := hB₀ b (by exact_mod_cast h₃.trans (he.trans hlow))
  refine ⟨z,b,k,w^72,w,⟨⟨hr,hb₁,(Nat.le_self_pow (by decide : (130:ℕ) ≠ 0) b).trans hb₃,
    hb₄,hw₂,?_,hm,?_⟩,
    hlow,hb₂,tail_unit h,hw₁,?_,hc,hf,hl,hb',hf',hlb'⟩⟩
  · refine (Nat.mul_le_mul_right _ hb₃).trans ?_
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by omega) (by omega : 89+1≤k'+200)).trans hz.2.2.2.2.2
  · refine (Nat.mul_le_mul_right ((w^72)^4) (Nat.mul_le_mul hw' hb₄)).trans ?_
    rw [← sq,← pow_mul,← pow_add]
    exact ((Nat.pow_le_pow_right (by omega) (by decide : 2+72*4 ≤ 290)).trans hs).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0<100))
  · exact ((Nat.le_mul_of_pos_left _ (by decide : 0<20)).trans_lt hc).trans_le
      ((Nat.pow_le_pow_right (by omega) (by decide : 292 ≤ 7*42)).trans
        (by rw [pow_mul];exact Nat.pow_le_pow_left (Nat.le_succ _) _))

end
end Barycenter.Five

-- FiveStage
namespace Barycenter.Five
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Eight Ladder
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

def sqMain5 (t w : ℕ) :=
   3*(edgeN t:ℝ)^3*(1*(4*log t)^2*(4*log t))/(w:ℝ)

lemma score_cost5 (h : Board t u F) (hu : window t u) (hs : Better5 t a z b k R w)
    (hf : ∀ x∈F,¬Pass5 x.1 x.2 w) :
    scorer5 ((boardPlane h z).thin b.primesLE) ((w^7).primesLE \ b.primesLE) w ≤
      (F.card:ℝ)*(116*scaleFactor t) + 116*sqMain5 t w := by
  have hw := hs.h1.trans hs.h3
  have hh := sum_le_sum (s:=F) fun x hx => row_cost5 (h x hx).1 hw hs.cap (hf x hx) z
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum] at hh
  conv_rhs at hh =>
    lhs
    rhs
    rw [sum_comm]
  conv_rhs at hh =>
    rhs
    rhs
    rw [sum_comm]
  have hv := square_cost5 (Combine.bounded h hu.1 hu.2.2 z) hw
  simp_rw [full_any] at hv
  have hbw := hs.h3.trans (Nat.le_self_pow (by decide : (7:ℕ)≠0) w)
  conv_rhs at hh =>
    lhs
    rhs
    simp only [← mul_sum]
  simp_rw [scorer5,split_any,union_sdiff_of_subset (Nat.primesLE_mono hbw)]
  unfold sqMain5
  linarith only [hh,hv]

lemma stage5 (h : Board t u F) (hu : window t u) (hs : Better5 t a z b k R w)
    (hf : ∀ x∈F,¬Pass5 x.1 x.2 w) :
    ∃ L : ℝ, L^8 ≤ loss8 t b R ∧
      ((boardPlane h z).thin b.primesLE).val ∅ ∅/(1080*(log (w^7:ℕ))^4) ≤
        (F.card:ℝ)*(116*scaleFactor t) + 116*sqMain5 t w + 184*(L + priceMain t b k R) := by
  let P := (w^7).primesLE \ b.primesLE
  have hv (i : ℕ) (hi : i∈P) : b < i ∧ i ≤ w^7 := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    have hh := Nat.mem_primesLE.mp h₁
    exact ⟨lt_of_not_ge fun he => h₂ (Nat.mem_primesLE.mpr ⟨he,hh.2⟩),hh.1⟩

  have hw := hs.h1.trans hs.h3
  have hr := hw.trans hs.h4
  have hwR : w^7 ≤ R := (Nat.pow_le_pow_right (by omega) (by decide : 7 ≤ 71)).trans
    ((Nat.le_mul_of_pos_left _ (pow_pos (by have := hs.h1;omega) _)).trans hs.h6)
  have hp : Weigh.medium P b R := ⟨fun _ h => (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2,
    fun i hi => ⟨(hv i hi).1,(hv i hi).2.trans hwR⟩⟩
  have hu' : w^68 ≤ R := (Nat.pow_le_pow_right (by omega) (by decide : 68 ≤ 71)).trans
    ((Nat.le_mul_of_pos_left _ (pow_pos (by have := hs.h1;omega) _)).trans hs.h6)
  have hq : Weigh.medium (P∪band5 w) b R := by
    refine ⟨fun l hl => ?_,fun l hl => ?_⟩
    · exact (mem_union.mp hl).elim (hp.1 l) fun h' => (band_info5 h').1
    exact (mem_union.mp hl).elim (hp.2 l) fun h' =>
      ⟨(hs.h3.trans (Nat.le_self_pow (by decide : (7:ℕ)≠0) w)).trans_lt (band_info5 h').2.1,(band_info5 h').2.2.trans hu'⟩
  have hb := Combine.bounded h hu.1 hu.2.2 z
  have he := Faces.short_faces hq (by have := hs.h1;omega) hr (hs.h3.trans hs.h4) hs.h6 hs.h7 hb
  refine ⟨_,he,?_⟩
  have hd := scorer_lower5 ((boardPlane h z).thin b.primesLE)
    (show P ⊆ (w^7).primesLE from sdiff_subset) (fun i hi => (hv i hi).1) ⟨hs.hb,hs.fb,hs.lb'⟩
    ⟨hs.hb.trans hs.h3,hs.frm,hs.ln⟩ (le_refl (w^71))
  exact hd.trans (add_le_add (score_cost5 h hu hs hf)
    (mul_le_mul_of_nonneg_left (total_error hq hs.h1 hr hb _ _) (by norm_num)))

end
end Barycenter.Five

-- FiveSmall
namespace Barycenter.Five
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Eight Ladder
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

lemma loss_small5 (h : Better5 t a z b k R w) (hl : Large t) {L : ℝ} (he : L^8 ≤ loss8 t b R) :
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

lemma price_small5 (h : Better5 t a z b k R w) (hl : Large t) :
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

lemma budget_small5 (h : Better5 t a z b k R w) (hl : Large t) :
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

lemma square_small5 (h : Better5 t a z b k R w) (hl : Large t) :
    sqMain5 t w ≤ toler t a := by
  have hv : 1 ≤ log t := by linarith [hl.h₁]
  have hc : 3*(100:ℝ)^3*64 ≤ log t := by linarith [hl.h₁]
  have hd := ((pow_le_pow_right₀ hv (by unfold B;omega : a+12+1+3 ≤ B a)).trans h.lb).trans
    (Nat.cast_le.mpr h.h3)
  refine le_trans (le_of_eq ?_) (squeeze hc (by positivity : 0 ≤ (t:ℝ)^3) hv hd)
  unfold sqMain5 edgeN
  rw [Nat.cast_mul,Nat.cast_ofNat]
  ring

end
end Barycenter.Five

-- FiveBoard
namespace Barycenter.Five
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Eight Ladder
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

lemma economy5 {L T F V : ℝ} (hl : 10^14 ≤ L) (ht : L^12 ≤ T)
    (hf : 0 ≤ F) (hv : 0 ≤ V)
    (he : F*(T/(9600*L^4)) ≤ 1080*L^4*(F*(116*(4*L)^3) + (116*V+184*(V+V)))+V) :
    F*T ≤ L^12*V := by
  have hp : 1 ≤ L := by linarith
  have hp' : 0 < L := by linarith
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at he
  have hh : 2*(1080*L^4*(F*(116*(4*L)^3))*(9600*L^4)) ≤ F*T := by
    have h₀ : 2*1080*116*64*9600*L^11 ≤ T := by
      refine le_trans ?_ ht
      rw [show L^12=L^11*L from pow_succ _ 11,mul_comm (L^11)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_left h₀ hf]
  have h₁ : 2*(1080*L^4*(116*V+184*(V+V))+V)*(9600*L^4) ≤ L^12*V := by
    have h₂ := pow_le_pow_right₀ hp (by decide : (4:ℕ) ≤ 8)
    have h₃ := pow_le_pow_right₀ hp (by decide : (9:ℕ) ≤ 12)
    have hu := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ L^8)
    linarith [mul_le_mul_of_nonneg_right h₂ hv,mul_le_mul_of_nonneg_right h₃ hv,
      mul_le_mul_of_nonneg_right hu hv, show 0 ≤ L^8*V by positivity]
  linarith only [he,hh,h₁]

theorem board5 (h : Board t u F) (hu : window t u) (hs : Better5 t a z b k R w)
    (hl : Large t) (hf : ∀ x∈F,¬Pass5 x.1 x.2 w) :
    (F.card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  have ht := hu.1
  have hp : 0 < log t := by linarith [hl.h₁]
  have hz := hs.h0.2.2.1
  have hz' : z ≤ t := (Nat.le_self_pow (by decide : (88:ℕ) ≠ 0) _).trans hs.h0.2.2.2.1
  have hw := hs.h1.trans hs.h3
  have hw' : w^7 ≤ t := ((Nat.pow_le_pow_right (by omega) (by decide : 7 ≤ 71)).trans
    ((Nat.le_mul_of_pos_left _ (pow_pos (by have := hs.h1;omega) _)).trans hs.h6)).trans hs.rt
  have hz₁ : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
  have hw₁ : 0 < log (w^7:ℕ) := log_pos (by exact_mod_cast (show 1 < w^7 from (by omega : 1 < w).trans_le (Nat.le_self_pow (by decide) _)))
  have hz₂ := log_le_log (by positivity : 0 < (z:ℝ)) (by exact_mod_cast hz' : (z:ℝ) ≤ t)
  have hw₂ := log_le_log (by positivity : 0 < ((w^7:ℕ):ℝ)) (by exact_mod_cast hw' : ((w^7:ℕ):ℝ) ≤ t)
  have hv : 0 ≤ toler t a := by unfold toler; positivity
  have h₁ := first_stage5 h hu hs.toStages5
  obtain ⟨L,hL,h₂⟩ := stage5 h hu hs hf
  have he := h₂.trans (add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_left (square_small5 hs hl) (by norm_num : (0:ℝ) ≤ 116)) _)
    (mul_le_mul_of_nonneg_left (add_le_add (loss_small5 hs hl hL)
      (price_small5 hs hl)) (by norm_num : (0:ℝ) ≤ 184)))
  rw [div_le_iff₀ (by positivity),mul_comm _ (1080*(log (w^7:ℕ))^4)] at he
  have hev : ((boardPlane h z).thin b.primesLE).val ∅ ∅ ≤
      1080*(log t)^4*((F.card:ℝ)*(116*(4*log t)^3)+ (116*toler t a + 184*(toler t a+toler t a))) := by
    unfold scaleFactor at he
    rw [add_assoc] at he
    exact he.trans (by gcongr)
  have h₀ : (t:ℝ)/(9600*(log t)^4) ≤ lossMain t z := by unfold lossMain;gcongr
  have hh := (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℝ) F.card)).trans
    (h₁.trans (add_le_add hev (budget_small5 hs hl)))
  have hh' := economy5 hl.h₁ hl.h₄ (Nat.cast_nonneg _) hv hh
  unfold toler at hh'
  rw [pow_add,← mul_div_assoc,le_div_iff₀ (by positivity)] at hh'
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ)*(log t)^12 by positivity)
  linarith only [hh']

end
end Barycenter.Five

-- FiveParent
namespace Barycenter.Five
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted Eight Ladder
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

def Strict5 (t u : ℕ) := 1 < u ∧ u.primeFactorsList.length ≤ 5 ∧
  ∀ p : ℕ,p.Prime → p∣u → t < p^42

def Accepted5 (t m y : ℕ) :=
  ∃ q r : ℕ, Pair m q ∧ r < m ∧ r.Prime ∧ q ≠ r ∧ Mid m q ∧ q+r=y ∧ Strict5 t (m-r)

lemma pass5_ok (ht : t < (w^7+1)^42) (h : Pass5 m y w) : Accepted5 t m y := by
  obtain ⟨q,r,hq,hr,hr',hd,hc,he,hp,hs⟩ := h
  have hg (l : ℕ) (hl : Nat.Prime l) (hu : l ∣ m-r) : w^7+1 ≤ l :=
    lt_of_not_ge (fun hlt => hp.2 l (Nat.mem_primesLE.mpr ⟨hlt,hl⟩) hu)
  exact ⟨q,r,hq,hr,hr',hd,hc,he,hp.1,hs,
    fun p h₁ h₂ => ht.trans_le (Nat.pow_le_pow_left (hg p h₁ h₂) _)⟩

def weak5 (t u : ℕ) := (grid t).filter fun x =>
  Triple.box t u x.1 x.2 ∧ Clean x.1 x.2 ∧ ¬Accepted5 t x.1 x.2

lemma weak5_board (t u : ℕ) : Board t u (weak5 t u) := by
  intro x hx
  obtain ⟨_,hh,hg,_⟩ := mem_filter.mp hx
  exact ⟨hh,hg⟩

theorem weak5_bound (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 12*t →
      ((weak5 t u).card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  filter_upwards [select5 a,large_eventually] with t hh hl u hu hu'
  obtain ⟨z,b,k,R,w,h⟩ := hh
  refine board5 (weak5_board t u) ⟨h.h0.1,hu,hu'⟩ h hl ?_
  intro x hx he
  obtain ⟨_,hb,_,hn⟩ := mem_filter.mp hx
  exact hn (pass5_ok h.tw he)


def deficient5 (t : ℕ) := weak5 t (6*t) ∪ weak5 t (11*t)

theorem few_deficient5 (a : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((deficient5 t).card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [weak5_bound (a+1),he.eventually_ge_atTop 2] with t h hl
  change 2 ≤ log t at hl
  have hp : 0 < log t := by linarith
  have hu : ((deficient5 t).card:ℝ) ≤ (weak5 t (6*t)).card + ((weak5 t (11*t)).card:ℝ) :=
    by exact_mod_cast card_union_le _ _
  have h₁ := h (6*t) (by omega) (by omega)
  have h₂ := h (11*t) (by omega) (by omega)
  rw [pow_succ] at h₁ h₂
  apply le_of_mul_le_mul_right _ hp
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hu (show 0≤ (log t)^a*log t by positivity),
    mul_le_mul_of_nonneg_right hl (sq_nonneg (t:ℝ))]

theorem accepted_grid5 :
    ∀ᶠ t : ℕ in atTop, ∀ m y : ℕ, 16*t ≤ m → m ≤ 20*t → m ≤ 2*y+12 → 2*y ≤ 3*m+12 →
      Clean m y → (m,y)∉deficient5 t → Accepted5 t m y := by
  filter_upwards [eventually_ge_atTop 16] with t ht' m y hm hm' hy hy' hg hf
  have hi : (m,y)∈grid t := mem_product.mpr
    ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  by_contra hc
  rcases le_total y m with h|h
  · have hb : Triple.box t (6*t) m y := ⟨ht',hm,hm',hy,hy',Or.inl ⟨h,rfl⟩⟩
    exact hf (mem_union_left _ (mem_filter.mpr ⟨hi,hb,hg,hc⟩))
  have hb : Triple.box t (11*t) m y := ⟨ht',hm,hm',hy,hy',Or.inr ⟨h,rfl⟩⟩
  exact hf (mem_union_right _ (mem_filter.mpr ⟨hi,hb,hg,hc⟩))

def exceptions5 (t : ℕ) := cases14.biUnion fun a =>
  (tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficient5 t

lemma exceptions5_count {t : ℕ} (ht : 16 ≤ t) : (exceptions5 t).card ≤ 14*(deficient5 t).card := by
  have h (a : ℕ × ℕ) (_ : a∈cases14) :
      ((tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficient5 t).card ≤ (deficient5 t).card := by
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
    (tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficient5 t)).trans (sum_le_sum h)
  rw [sum_const,smul_eq_mul,show cases14.card=14 by unfold cases14; simp] at hh
  exact hh

theorem few_exceptions5 (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((exceptions5 t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [few_deficient5 (A+1),he.eventually_ge_atTop 14,
    eventually_ge_atTop 16] with t h hl ht
  change 14 ≤ log t at hl
  have hp : 0 < log t := by linarith
  have hm : ((exceptions5 t).card:ℝ) ≤ 14*(deficient5 t).card := by exact_mod_cast exceptions5_count ht
  rw [pow_succ] at h
  exact (mul_le_mul_of_nonneg_right hm (pow_nonneg hp.le A)).trans
    (by linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ ((deficient5 t).card:ℝ)*(log t)^A by positivity)])


theorem every_shift5 :
    ∀ᶠ t : ℕ in atTop, ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉exceptions5 t →
      ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
        ((2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*p+2*e+2*j-6)%3) → Accepted5 t (2*n+2*e) (4*p+2*e+2*j-6) := by
  filter_upwards [accepted_grid5,eventually_ge_atTop 16] with t h ht n p hn hn' hm hf e j he hj hg
  have hh := hm
  unfold Mid at hh
  have hx : (n,p) ∈ tested t := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨hn,hn'⟩,mem_range.mpr (by omega)⟩,hm⟩
  refine h _ _ (by omega) (by omega) (by omega) (by omega)
    ⟨by omega,by omega,hg⟩ ?_
  intro h₁
  exact hf (mem_biUnion.mpr ⟨(e,j),mem_product.mpr
    ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,mem_filter.mpr ⟨hx,h₁⟩⟩)

theorem within_two5 :
    ∀ᶠ t : ℕ in atTop, ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉exceptions5 t →
      ∀ e : ℕ, e ≤ 1 → ∃ y, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*n+2*e)%3=y%3 ∧ Accepted5 t (2*n+2*e) y := by
  filter_upwards [every_shift5,eventually_ge_atTop 16] with t h ht n p hn hn' hm hf e he
  let j := 4 - ((2*p+e+1+(2*n+2*e))%3)
  have hh := hm
  unfold Mid at hh
  have hg : (2*n+2*e)%3=(4*p+2*e+2*j-6)%3 := by unfold j; omega
  exact ⟨4*p+2*e+2*j-6,by unfold Nat.dist j; omega,hg,
    h n p hn hn' hm hf e j he (by unfold j; omega) (Or.inr hg)⟩


theorem relative5 (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((exceptions5 t).card:ℝ)*(log t)^A ≤ (actual t).card := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [few_exceptions5 (A+3),he.eventually_ge_atTop 256,actual_lower] with t h hl ht
  change 256 ≤ log t at hl
  have hp : 0 < log t := by linarith
  rw [pow_add] at h
  apply le_of_mul_le_mul_right _ (show 0 < 256*(log t)^2 by positivity)
  linarith [mul_le_mul_of_nonneg_right hl
    (show 0 ≤ ((exceptions5 t).card:ℝ)*(log t)^A*(log t)^2 by positivity)]


end
end Barycenter.Five
#print axioms Barycenter.Five.compare5
#print axioms Barycenter.Five.density_bound
#print axioms Barycenter.Five.advance5
#print axioms Barycenter.Five.table
#print axioms Barycenter.Five.debit_cost
#print axioms Barycenter.Five.scorer_lower5
#print axioms Barycenter.Five.tally5
#print axioms Barycenter.Five.row_cost5
#print axioms Barycenter.Five.select5
#print axioms Barycenter.Five.stage5
#print axioms Barycenter.Five.board5
#print axioms Barycenter.Five.weak5_bound
#print axioms Barycenter.Five.few_exceptions5
#print axioms Barycenter.Five.every_shift5
#print axioms Barycenter.Five.within_two5
#print axioms Barycenter.Five.relative5
