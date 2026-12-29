-- Harmonic estimates for a four-cell path of rational frequencies.
-- Partial result. Compile FourthCube first.
import FourthCube

-- FreqBucket
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}

def pool (Q : ℕ) : Finset PairNat := (Icc 1 Q ×ˢ range Q).filter fun x => x.2 < x.1
lemma in_pool : x∈pool Q ↔ 1 ≤ x.1 ∧ x.1 ≤ Q ∧ x.2 < x.1 := by
  simp only [pool,mem_filter,mem_product,mem_Icc,mem_range]
  omega

def wt (x : PairNat) := 1/(x.1:ℝ)
def num (x y : PairNat) := x.2*y.1 + x.1*y.2
def den (x y : PairNat) := x.1*y.1
def res (x y : PairNat) := num x y % den x y
def gap (r : Bool) (x y : PairNat) := if r then den x y-res x y else res x y
def fact (x : PairNat) := Nat.gcd x.1 x.2
def red (x : PairNat) := x.1/fact x
def bucket (r : Bool) (x y : PairNat) := (gap r x y / fact x, y.1 / red x)

lemma wt_pos (x : PairNat) : 0 ≤ wt x := by unfold wt;positivity
lemma res_swap (x y : PairNat) : res x y = res y x := by
  simp only [res,num,den,mul_comm x.1 y.1,mul_comm x.1 y.2,mul_comm x.2 y.1,
    add_comm (y.1*x.2)]

lemma fact_pos (hx : x∈pool Q) : 0 < fact x :=
  Nat.gcd_pos_of_pos_left _ (in_pool.mp hx).1
lemma factor (x : PairNat) : fact x * red x = x.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

lemma red_pos (hx : x∈pool Q) : 0 < red x := by
  have h := factor x
  have hv := (in_pool.mp hx).1
  by_contra! hh
  rw [Nat.eq_zero_of_le_zero hh,mul_zero] at h
  omega
lemma red_le (hx : x∈pool Q) : red x ≤ Q :=
  (Nat.div_le_self _ _).trans (in_pool.mp hx).2.1

lemma gap_info (r : Bool) (hx : x∈pool Q) (hy : y∈pool Q) (he : res x y ≠ 0) :
    0 < gap r x y ∧ gap r x y ≤ Q^2 ∧ fact x ∣ gap r x y := by
  obtain ⟨ha,hb,_⟩ := in_pool.mp hx
  obtain ⟨hc,hd,_⟩ := in_pool.mp hy
  have hp : res x y < den x y := Nat.mod_lt _ (Nat.mul_pos ha hc)
  have hu : den x y ≤ Q^2 := by rw [sq];exact Nat.mul_le_mul hb hd
  have hm : fact x ∣ den x y := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have hs : fact x ∣ num x y := dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
  have ht : fact x ∣ res x y := (Nat.dvd_mod_iff hm).mpr hs
  unfold gap
  split
  · exact ⟨by omega,by omega,Nat.dvd_sub hm ht⟩
  exact ⟨by omega,by omega,ht⟩

lemma gap_inj (hx : x∈pool Q) (hy : y∈pool Q) (hv : v∈pool Q)
    (r : Bool) (he : gap r x y = gap r x v) (ht : y.1 / red x = v.1 / red x) : y=v := by
  obtain ⟨ha,_,_⟩ := in_pool.mp hx
  obtain ⟨hb,_,hc⟩ := in_pool.mp hy
  obtain ⟨hd,_,hf⟩ := in_pool.mp hv
  have hm (p : PairNat) : res x p ≡ x.2*p.1 [MOD x.1] := by
    have hi : res x p ≡ num x p [MOD x.1] :=
      (Nat.mod_modEq _ (den x p)).of_dvd (dvd_mul_right _ _)
    exact hi.trans (by simp [num,Nat.ModEq,Nat.add_mod])
  have hi (p : PairNat) (h : 0 < p.1) :
      den x p - res x p + x.2*p.1 ≡ 0 [MOD x.1] := by
    refine ((hm p).symm.add_left _).trans ?_
    rw [Nat.sub_add_cancel (show res x p ≤ den x p from (Nat.mod_lt _ (Nat.mul_pos ha h)).le)]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hh : x.2*y.1 ≡ x.2*v.1 [MOD x.1] := by
    unfold gap at he
    split at he
    · have h := hi y hb
      rw [he] at h
      exact Nat.ModEq.add_left_cancel' _ (h.trans (hi v hd).symm)
    exact (hm y).symm.trans (he ▸ hm v)
  have hr : y.1 ≡ v.1 [MOD red x] := Nat.ModEq.cancel_left_div_gcd ha hh
  have h₁ : y.1 = v.1 := by
    have hu := Nat.mod_add_div y.1 (red x)
    rw [show y.1%red x = v.1%red x from hr,ht,Nat.mod_add_div] at hu
    exact hu.symm
  have hn : den x y = den x v := by rw [den,den,h₁]
  have hh₁ : res x y = res x v := by
    unfold gap at he
    have h₂ : res x y < den x y := Nat.mod_lt _ (Nat.mul_pos ha hb)
    have h₃ : res x v < den x v := Nat.mod_lt _ (Nat.mul_pos ha hd)
    split at he <;> omega
  unfold res num den at hh₁
  rw [h₁] at hh₁
  have h₂ : y.2 ≡ v.2 [MOD v.1] :=
    Nat.ModEq.mul_left_cancel' (by omega : x.1 ≠ 0)
      (Nat.ModEq.add_left_cancel' (x.2*v.1) hh₁)
  unfold Nat.ModEq at h₂
  rw [Nat.mod_eq_of_lt (hc.trans_eq h₁),Nat.mod_eq_of_lt hf] at h₂
  exact Prod.ext h₁ h₂

end
end Barycenter.Frequencies

-- FreqOff
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}

def logs (Q : ℕ) := 1 + log Q
lemma logs_pos (h : 1 ≤ Q) : 1 ≤ logs Q := le_add_of_nonneg_right
  (Real.log_nonneg (by exact_mod_cast h))
lemma reciprocal_bound (Q : ℕ) : ∑ i∈Icc 1 Q,1/(i:ℝ) ≤ logs Q := by
  simpa only [logs,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
    using harmonic_le_one_add_log Q

lemma bucket_bound (r : Bool) (hx : x∈pool Q) :
    ∑ y∈(pool Q).filter (fun y => res x y ≠ 0),(x.1:ℝ)/gap r x y ≤
      (2*(Q:ℝ))*logs (Q^2) := by
  let S := (pool Q).filter fun y => res x y ≠ 0
  let A := Icc 1 (Q^2) ×ˢ range (Q/red x+1)
  have hp := fact_pos hx
  have hv := red_pos hx
  have hr := red_le hx
  have hh (y : PairNat) (hy : y∈S) : fact x ∣ gap r x y :=
    (gap_info r hx (mem_filter.mp hy).1 (mem_filter.mp hy).2).2.2
  have hi : Set.InjOn (bucket r x) S := by
    intro y hy v hv' he
    have h := congrArg (fun u : PairNat => fact x*u.1) he
    simp only [bucket,Nat.mul_div_cancel' (hh y hy),Nat.mul_div_cancel' (hh v hv')] at h
    exact gap_inj hx (mem_filter.mp hy).1 (mem_filter.mp hv').1 r h (congrArg Prod.snd he)
  have hs : S.image (bucket r x) ⊆ A := by
    intro u hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    obtain ⟨h₁,h₂,h₃⟩ := gap_info r hx hy he
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hp).mpr
      (by rw [one_mul];exact Nat.le_of_dvd h₁ h₃),(Nat.div_le_self _ _).trans h₂⟩,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (in_pool.mp hy).2.1))⟩
  let f := fun u : PairNat => (red x:ℝ)*(1/(u.1:ℝ))
  have he : ∑ y∈S,(x.1:ℝ)/gap r x y = ∑ u∈S.image (bucket r x),f u := by
    rw [sum_image hi]
    refine sum_congr rfl fun y hy => ?_
    change (x.1:ℝ)/gap r x y=(red x:ℝ)*(1/((gap r x y/fact x:ℕ):ℝ))
    rw [Nat.cast_div (hh _ hy) (by positivity),one_div,inv_div,← mul_div_assoc]
    rw [mul_comm (red x:ℝ),← Nat.cast_mul,factor]
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun u _ _ => by unfold f; positivity)).trans ?_
  have hh' : (((Q/red x+1:ℕ):ℝ))*(red x:ℝ) ≤ 2*(Q:ℝ) := by
    have h := Nat.div_mul_le_self Q (red x)
    exact_mod_cast (show (Q/red x+1)*red x ≤ 2*Q by rw [add_mul,one_mul];omega)
  have ha := reciprocal_bound (Q^2)
  have hb := sum_nonneg (s:=Icc 1 (Q^2)) (fun i _ => by positivity : ∀ i∈Icc 1 (Q^2),0 ≤ 1/(i:ℝ))
  unfold A f
  rw [sum_product]
  simp only [sum_const,card_range,nsmul_eq_mul,← mul_sum,← mul_assoc]
  exact mul_le_mul hh' ha hb (by positivity)

end
end Barycenter.Frequencies

-- FreqDiagonal
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}

lemma pool_sum (f : PairNat → ℝ) (Q : ℕ) :
    ∑ x∈pool Q,f x = ∑ d∈Icc 1 Q, ∑ a∈range d, f (d,a) := by
  rw [pool,sum_filter,sum_product]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter]
  have hh : (range Q).filter (fun a => a < d)=range d := by
    ext a
    have h := (mem_Icc.mp hd).2
    simp only [mem_filter,mem_range]
    omega
  rw [hh]

lemma wt_total (Q : ℕ) : ∑ x∈pool Q,wt x = (Q:ℝ) := by
  rw [pool_sum]
  have hh (d : ℕ) (hd : d∈Icc 1 Q) : (∑ a∈range d,wt (d,a))=1 := by
    have h := (mem_Icc.mp hd).1
    simp only [wt,sum_const,card_range,nsmul_eq_mul]
    field_simp
  rw [sum_congr rfl hh]
  simp

lemma diag_dvd (hx : x∈pool Q) (he : res x y = 0) : red x ∣ y.1 := by
  have ha := (in_pool.mp hx).1
  have hi : num x y ≡ 0 [MOD x.1] :=
    (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero he)).of_dvd (dvd_mul_right _ _)
  have hv : x.2*y.1 ≡ x.2*0 [MOD x.1] := by
    rw [mul_zero]
    exact (show x.2*y.1 ≡ num x y [MOD x.1] by simp [num,Nat.ModEq,Nat.add_mod]).trans hi
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.cancel_left_div_gcd ha hv)

lemma diag_row (hx : x∈pool Q) :
    ∑ y∈(pool Q).filter (fun y => res x y = 0),wt y ≤ logs Q / (red x:ℝ) := by
  let S := (pool Q).filter (fun y => res x y = 0)
  let g := fun y : PairNat => y.1/red x
  have hr := red_pos hx
  have hs : S.image g ⊆ Icc 1 Q := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    obtain ⟨ha,hb,_⟩ := in_pool.mp hy
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hr).mpr
      (by rw [one_mul];exact Nat.le_of_dvd ha (diag_dvd hx he)),(Nat.div_le_self _ _).trans hb⟩
  have hi : Set.InjOn g S := by
    intro y hy v hv he
    obtain ⟨hy,hh⟩ := mem_filter.mp hy
    obtain ⟨hv,hh'⟩ := mem_filter.mp hv
    exact gap_inj hx hy hv false (by simp [gap,hh,hh']) he
  have hu (y : PairNat) (hy : y∈S) : wt y = (1/(g y:ℝ))/red x := by
    unfold wt g
    rw [Nat.cast_div (diag_dvd hx (mem_filter.mp hy).2) (by positivity)]
    have hp := (in_pool.mp (mem_filter.mp hy).1).1
    field_simp
  rw [sum_congr rfl hu,← sum_div,← sum_image (f:=fun i : ℕ => 1/(i:ℝ)) hi]
  exact div_le_div_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    (reciprocal_bound _)) (by positivity)

end
end Barycenter.Frequencies

-- FreqExact
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}

def simpPair (x : PairNat) : ℕ × PairNat := (fact x,red x,x.2/fact x)

lemma unsimp (x : PairNat) :
    ((simpPair x).1*(simpPair x).2.1,(simpPair x).1*(simpPair x).2.2)=x :=
  Prod.ext (factor x) (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _))

lemma simp_image (Q : ℕ) : (pool Q).image simpPair ⊆ Icc 1 Q ×ˢ pool Q := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨ha,hb,hc⟩ := in_pool.mp hx
  have hh := fact_pos hx
  refine mem_product.mpr ⟨mem_Icc.mpr ⟨hh,(Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)).trans hb⟩,
    in_pool.mpr ⟨red_pos hx,red_le hx,?_⟩⟩
  change x.2/fact x < red x
  exact (Nat.div_lt_iff_lt_mul hh).mpr (by rw [mul_comm,factor];exact hc)

lemma simp_sum (Q : ℕ) :
    ∑ x∈pool Q,wt x*(1/(red x:ℝ)) ≤ (logs Q)^2 := by
  let f := fun x : ℕ × PairNat => 1/(x.1:ℝ)*(wt x.2 * wt x.2)
  have hi : Function.Injective simpPair :=
    Function.LeftInverse.injective (g:=fun x : ℕ × PairNat => (x.1*x.2.1,x.1*x.2.2)) unsimp
  have he (x : PairNat) : wt x*(1/(red x:ℝ))=f (simpPair x) := by
    change 1/(x.1:ℝ)*(1/(red x:ℝ)) = 1/(fact x:ℝ)*(1/(red x:ℝ)*(1/(red x:ℝ)))
    conv_lhs => lhs;rhs;rw [← factor x,Nat.cast_mul]
    simp only [one_div,mul_inv_rev]
    ring
  simp_rw [he]
  rw [← sum_image hi.injOn]
  refine (sum_le_sum_of_subset_of_nonneg (simp_image Q)
    (fun i _ _ => by unfold f wt;positivity)).trans ?_
  have hh : ∑ y∈pool Q,wt y * wt y = ∑ i∈Icc 1 Q,1/(i:ℝ) := by
    rw [pool_sum]
    refine sum_congr rfl fun d hd => ?_
    have hh := (mem_Icc.mp hd).1
    simp only [wt,sum_const,card_range,nsmul_eq_mul]
    field_simp
  unfold f
  rw [sum_product]
  simp_rw [← mul_sum,hh]
  rw [← sum_mul,← sq]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (reciprocal_bound Q) _

lemma diag_total (hQ : 1 ≤ Q) :
    ∑ x∈pool Q,wt x * (∑ y∈(pool Q).filter (fun y => res x y = 0),wt y) ≤
      (logs Q)^3 := by
  have hp := logs_pos hQ
  have he := sum_le_sum (s:=pool Q) (fun x h => mul_le_mul_of_nonneg_left (diag_row h) (wt_pos x))
  refine he.trans ?_
  have hv (x : PairNat) : wt x * (logs Q / red x) = wt x*(1/(red x:ℝ))*logs Q := by ring
  simp_rw [hv,← sum_mul]
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (simp_sum Q) (by linarith)
end
end Barycenter.Frequencies

-- FreqNeighbor
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}

def diff (N : ℕ) (x y : PairNat) : ℝ :=
  if res x y = 0 then 0 else (den x y:ℝ)/N*(1/(gap false x y:ℝ)+1/(gap true x y:ℝ))
def full (N : ℕ) (x y : PairNat) : ℝ := if res x y=0 then 1 else diff N x y
def singleCost (Q N : ℕ) := 4*(Q:ℝ)*logs (Q^2)/N

lemma diff_symm (N : ℕ) (x y : PairNat) : diff N x y = diff N y x := by
  have hd : den x y = den y x := mul_comm _ _
  simp only [diff,gap,hd,res_swap x y]

lemma diff_pos (N : ℕ) (x y : PairNat) : 0 ≤ diff N x y := by
  unfold diff
  split <;> positivity
lemma full_pos (N : ℕ) (x y : PairNat) : 0 ≤ full N x y := by
  unfold full
  split
  · norm_num
  exact diff_pos _ _ _

lemma single_pos (h : 1 ≤ Q) (N : ℕ) : 0 ≤ singleCost Q N := by
  have ht := logs_pos (one_le_pow₀ (n:=2) h)
  unfold singleCost
  exact div_nonneg (mul_nonneg (by positivity) ((by norm_num : (0:ℝ) ≤ 1).trans ht)) (by positivity)

lemma off_row (hx : x∈pool Q) (N : ℕ) :
    ∑ y∈pool Q,wt y * diff N x y ≤ singleCost Q N := by
  let S := (pool Q).filter fun y => res x y ≠ 0
  have he : ∑ y∈pool Q,wt y * diff N x y = ∑ y∈S,
      ((x.1:ℝ)/gap false x y + (x.1:ℝ)/gap true x y)/N := by
    refine (sum_subset (show S ⊆ pool Q from filter_subset _ _) (f:=fun y => wt y*diff N x y) ?_).symm.trans ?_
    · intro y hy hh
      have hm : res x y = 0 := Classical.byContradiction fun h => hh (mem_filter.mpr ⟨hy,h⟩)
      simp [hm,diff]
    · refine sum_congr rfl fun y hy => ?_
      obtain ⟨hy,h⟩ := mem_filter.mp hy
      have hh := (in_pool.mp hy).1
      rw [diff,ite_eq_right h,wt,den,Nat.cast_mul]
      rw [show 1/(y.1:ℝ)*((x.1:ℝ)*y.1/N*(1/(gap false x y:ℝ)+1/(gap true x y:ℝ))) =
        (1/(y.1:ℝ)*y.1)*(((x.1:ℝ)/gap false x y+(x.1:ℝ)/gap true x y)/N) by ring,
        one_div,inv_mul_cancel₀ (by positivity),one_mul]

  rw [he,← sum_div,sum_add_distrib]
  exact div_le_div_of_nonneg_right (((add_le_add (bucket_bound false hx)
    (bucket_bound true hx))).trans_eq (by ring)) (Nat.cast_nonneg _)

end
end Barycenter.Frequencies

-- FreqPath
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}

def diag (Q : ℕ) (x : PairNat) :=
  ∑ y∈(pool Q).filter (fun y => res x y=0),wt y

def adj (Q N : ℕ) (x : PairNat) :=
  ∑ y∈pool Q,wt y * full N x y

def edge (N : ℕ) (x y : PairNat) := wt x * wt y * diff N x y

lemma edge_pos (N : ℕ) (x y : PairNat) : 0 ≤ edge N x y :=
  mul_nonneg (mul_nonneg (wt_pos x) (wt_pos y)) (diff_pos N x y)

lemma diag_pos (Q : ℕ) (x : PairNat) : 0 ≤ diag Q x := sum_nonneg fun _ _ => wt_pos _
lemma adj_pos (Q N : ℕ) (x : PairNat) : 0 ≤ adj Q N x :=
  sum_nonneg fun _ _ => mul_nonneg (wt_pos _) (full_pos _ _ _)

lemma adj_bound (hx : x∈pool Q) (N : ℕ) :
    adj Q N x ≤ diag Q x + singleCost Q N := by
  unfold adj diag
  rw [sum_filter]
  refine le_trans ?_ (add_le_add_right (off_row hx N) _)
  rw [← sum_add_distrib]
  exact sum_le_sum fun y _ => by by_cases h : res x y=0 <;> simp [full,diff,h]

lemma edge_sum (Q N : ℕ) :
    ∑ x∈pool Q,∑ y∈pool Q,edge N x y ≤ (Q:ℝ)*singleCost Q N := by
  have h (x : PairNat) (hx : x∈pool Q) : ∑ y∈pool Q,edge N x y ≤ wt x*singleCost Q N := by
    unfold edge
    simp only [mul_assoc,← mul_sum]
    exact mul_le_mul_of_nonneg_left (off_row hx N) (wt_pos x)
  exact (sum_le_sum h).trans_eq (by rw [← sum_mul,wt_total])

lemma diag_edge_sum (hQ : 1≤Q) (N : ℕ) :
    ∑ x∈pool Q,∑ y∈pool Q,edge N x y * diag Q x ≤ (logs Q)^3*singleCost Q N := by
  have h (x : PairNat) (hx : x∈pool Q) :
      ∑ y∈pool Q,edge N x y * diag Q x ≤ wt x * diag Q x * singleCost Q N := by
    rw [← sum_mul,mul_right_comm (wt x) (diag Q x)]
    refine mul_le_mul_of_nonneg_right ?_ (diag_pos _ _)
    unfold edge
    simp only [mul_assoc,← mul_sum]
    exact mul_le_mul_of_nonneg_left (off_row hx N) (wt_pos x)
  have hh := sum_le_sum h
  rw [← sum_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (diag_total hQ) (single_pos hQ N))

def chainCost (Q N : ℕ) := (Q:ℝ)*(singleCost Q N)^3 +
  2*((logs Q)^3*singleCost Q N)*(logs Q+singleCost Q N)

lemma path (Q N : ℕ) (hQ : 1 ≤ Q) :
    ∑ x∈pool Q,∑ y∈pool Q,edge N x y * (adj Q N x * adj Q N y) ≤ chainCost Q N := by
  let T := singleCost Q N
  let M := logs Q
  have ht : 0 ≤ T := single_pos hQ N
  have hm : 0 ≤ M := (by norm_num : (0:ℝ) ≤ 1).trans (logs_pos hQ)
  have he (x : PairNat) (hx : x∈pool Q) : diag Q x ≤ M := by
    have h := red_pos hx
    exact (diag_row hx).trans (div_le_self hm (by exact_mod_cast h))
  have hh (x y : PairNat) (hx : x∈pool Q) (hy : y∈pool Q) :
      edge N x y * (adj Q N x * adj Q N y) ≤
        edge N x y * T^2 + (edge N x y * diag Q x+edge N x y * diag Q y)*(M+T) := by
    have hv : adj Q N x * adj Q N y ≤ (diag Q x+T)*(diag Q y+T) :=
      mul_le_mul (adj_bound hx N) (adj_bound hy N) (adj_pos _ _ _) (add_nonneg (diag_pos _ _) ht)
    have hu : adj Q N x * adj Q N y ≤ T^2+(diag Q x+diag Q y)*(M+T) := by
      linarith only [hv,mul_le_mul_of_nonneg_left (he y hy) (diag_pos Q x),mul_nonneg hm (diag_pos Q y)]
    exact (mul_le_mul_of_nonneg_left hu (edge_pos N x y)).trans_eq (by ring)
  have hu := sum_le_sum (s:=pool Q) fun x hx => sum_le_sum (s:=pool Q) fun y hy => hh x y hx hy
  simp only [sum_add_distrib,← sum_mul] at hu
  have hs : (∑ x∈pool Q,∑ y∈pool Q,edge N x y * diag Q y) =
      ∑ x∈pool Q,∑ y∈pool Q,edge N x y * diag Q x := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [edge,edge,diff_symm N x y,mul_comm (wt x)]
  rw [hs] at hu
  have hdiag := diag_edge_sum hQ N
  simp only [← sum_mul] at hdiag
  refine hu.trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right (edge_sum Q N) (sq_nonneg T))
    (mul_le_mul_of_nonneg_right (add_le_add hdiag (diag_edge_sum hQ N))
      (add_nonneg hm ht))).trans_eq ?_
  unfold chainCost M T
  ring

end
end Barycenter.Frequencies

-- FreqKernel
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}

open AnalyticNumberTheory.ExponentialSums

def phase (x : PairNat) := e ((x.2:ℝ)/x.1)
def kernel (N : ℕ) (z : ℂ) := (∑ i∈range N,z^i)/(N:ℂ)

lemma phase_unit (x : PairNat) : ‖phase x‖=1 := norm_e _
lemma phase_mul (hx : 0 < x.1) (hy : 0 < y.1) :
    phase x * phase y = e ((num x y:ℝ)/den x y) := by
  rw [phase,phase,← e_add,num,den,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  congr 1
  field_simp

lemma kernel_one (hn : 0<N) : kernel N 1=1 := by
  simp [kernel,hn.ne']
lemma kernel_null {z : ℂ} (hn : z ≠ 1) (he : z^N=1) : kernel N z = 0 := by
  rw [kernel,geom_sum_eq hn,he,sub_self,zero_div,zero_div]

lemma kernel_unit {z : ℂ} (hz : ‖z‖=1) (N : ℕ) : ‖kernel N z‖ ≤ 1 := by
  rw [kernel,norm_div,Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity : (0:ℝ)≤N)).trans ?_
  simp only [norm_pow,hz,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
  rcases Nat.eq_zero_or_pos N with h|h
  · simp [h]
  rw [div_self (by positivity : (N:ℝ) ≠ 0)]

lemma kernel_point {z : ℂ} (hz : ‖z‖=1) (hn : z ≠ 1) (N : ℕ) :
    ‖kernel N z‖ ≤ 2/‖1-z‖/(N:ℝ) := by
  rw [kernel,norm_div,Complex.norm_natCast,geom_sum_eq hn,norm_div,norm_sub_rev z 1]
  have hh := norm_sub_le (z^N) 1
  rw [norm_pow,hz,one_pow,norm_one] at hh
  gcongr
  linarith

lemma kernel_near (hx : x∈pool Q) (hy : y∈pool Q) (he : res x y ≠ 0) (N : ℕ) :
    ‖kernel N (phase x*phase y)‖ ≤ diff N x y := by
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
  have hn : e a ≠ 1 := (e_ne_one_iff _).mpr ((distToInt_pos_iff _).mp hp)
  rw [phase_mul ha hb,diff,ite_eq_right he]
  refine (kernel_point (norm_e a) hn N).trans ?_
  have hs := four_mul_distToInt_le_norm_one_sub_e a
  have hh : 2/‖1-e a‖ ≤ 1/distToInt a := by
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

lemma collision (hx : x∈pool Q) (hy : y∈pool Q) (he : res x y = 0) :
    phase x*phase y=1 := by
  have hd : 0 < den x y := Nat.mul_pos (in_pool.mp hx).1 (in_pool.mp hy).1
  rw [phase_mul (in_pool.mp hx).1 (in_pool.mp hy).1,
    ← Nat.cast_div (Nat.dvd_of_mod_eq_zero he) (by positivity : (den x y:ℝ) ≠ 0),e_natCast]

lemma kernel_edge (hx : x∈pool Q) (hy : y∈pool Q) (N : ℕ) :
    ‖kernel N (phase x*phase y)‖ ≤ full N x y := by
  unfold full
  split
  next h => rw [collision hx hy h]; exact kernel_unit (norm_one) N
  next h => exact kernel_near hx hy h N

end
end Barycenter.Frequencies

-- FreqRotate
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}
open AnalyticNumberTheory.ExponentialSums
variable {m n : ℕ}

lemma rotate_aux (hm : 0 < m) (f : ℂ → ℝ) (z : ℂ) :
    ∑ a∈range m,f (phase (m,a)*(e (1/(m:ℝ))*z)) =
    ∑ a∈range m,f (phase (m,a)*z) := by
  let g := fun a : ℕ => f (phase (m,a)*z)
  have ht : g m=g 0 := by
    simp [g,phase,div_self (by positivity : (m:ℝ) ≠ 0),e_zero,show e 1=1 by simpa using e_natCast 1]
  have he (a : ℕ) : f (phase (m,a)*(e (1/(m:ℝ))*z))=g (a+1) := by
    simp [phase,g,← mul_assoc,← e_add,add_div]
  simp_rw [he]
  have hh := sum_range_succ' g m
  rw [sum_range_succ,ht] at hh
  exact (add_right_cancel hh).symm

lemma rotate (hm : 0 < m) (f : ℂ → ℝ) (k : ℤ) :
    ∑ a∈range m,f (phase (m,a)*e ((k:ℝ)/m)) =
    ∑ a∈range m,f (phase (m,a)) := by
  induction k using Int.induction_on with
  | zero => simp [e_zero]
  | succ k ih =>
    rw [Int.cast_add,Int.cast_one,add_div,add_comm ((↑(k:ℤ):ℝ)/m),e_add,rotate_aux hm]
    exact ih
  | pred k ih =>
    rw [← rotate_aux hm f (e (((-(k:ℤ)-1:ℤ):ℝ)/m)),← e_add,← add_div]
    rw [show (1:ℝ)+((-(k:ℤ)-1:ℤ):ℝ)=((-(k:ℤ):ℤ):ℝ) by push_cast;ring]
    exact ih

lemma phase_lift (hm : 0 < m) (hd : m∣L) (hL : 0<L) (a : ℕ) :
    phase (m,a) = e ((((a*(L/m):ℕ):ℤ):ℝ)/L) := by
  have hcast (u : ℕ) : ((u:ℤ):ℝ)=(u:ℝ) := by norm_cast
  rw [phase,hcast,Nat.cast_mul,Nat.cast_div hd (by positivity : (m:ℝ) ≠ 0)]
  congr 1
  field_simp

lemma phase_split (hm : 0 < m) (hn : 0 < n) (u : ℕ) :
    ∃ a b : ℤ, phase (Nat.lcm m n,u) = e ((a:ℝ)/m)*e ((b:ℝ)/n) := by
  refine ⟨u*Nat.gcdB m n,u*Nat.gcdA m n,?_⟩
  rw [← e_add]
  have hg : (Nat.gcd m n:ℝ)=(m:ℝ)*(Nat.gcdA m n:ℝ)+(n:ℝ)*(Nat.gcdB m n:ℝ) := by
    exact_mod_cast Nat.gcd_eq_gcd_ab m n
  have hl : (Nat.gcd m n:ℝ)*(Nat.lcm m n:ℝ)=(m:ℝ)*n := by exact_mod_cast Nat.gcd_mul_lcm m n
  have hp := Nat.lcm_pos hm hn
  unfold phase
  push_cast
  congr 1
  field_simp
  linear_combination -(u:ℝ) * hl + (u:ℝ) * (Nat.lcm m n:ℝ) * hg

end
end Barycenter.Frequencies

-- FreqCell
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}
open AnalyticNumberTheory.ExponentialSums
variable {m n : ℕ}

lemma twirl (hm : 0 < m) (hn : 0 < n) (f : ℂ → ℝ) (h : ℕ) :
    (∑ a∈range m,∑ b∈range n,f (phase (m,a)*phase (n,b)*phase (Nat.lcm m n,h))) =
     ∑ a∈range m,∑ b∈range n,f (phase (m,a)*phase (n,b)) := by
  obtain ⟨u,v,he⟩ := phase_split hm hn h
  simp_rw [he,mul_mul_mul_comm (phase (m,_)) (phase (n,_))]
  refine (sum_congr rfl (fun a _ => rotate hn (fun z =>
    f (phase (m,a)*e ((u:ℝ)/m)*z)) v)).trans ?_
  exact rotate hm (fun z => ∑ b∈range n,f (z*phase (n,b))) u

lemma run (hm : 0 < m) (hn : 0 < n) (f : ℂ → ℝ) (a b : ℕ) :
    (∑ h∈range (Nat.lcm m n),f (phase (m,a)*phase (n,b)*phase (Nat.lcm m n,h))) =
    ∑ h∈range (Nat.lcm m n),f (phase (Nat.lcm m n,h)) := by
  let L := Nat.lcm m n
  have hp := Nat.lcm_pos hm hn
  rw [phase_lift hm (Nat.dvd_lcm_left m n) hp,phase_lift hn (Nat.dvd_lcm_right m n) hp]
  simp_rw [← e_add,← add_div,← Int.cast_add,mul_comm (e _)]
  exact rotate hp f _

lemma cell (hm : 0 < m) (hn : 0 < n) (f : ℂ → ℝ) :
    (∑ a∈range m,∑ b∈range n,wt (m,a) * wt (n,b) * f (phase (m,a)*phase (n,b))) =
      ∑ h∈range (Nat.lcm m n),wt (Nat.lcm m n,h)*f (phase (Nat.lcm m n,h)) := by
  have ht := sum_congr (s₁:=range (Nat.lcm m n)) rfl (fun h _ => twirl hm hn f h)
  rw [sum_comm] at ht
  conv_lhs at ht =>
    arg 2
    ext a
    rw [sum_comm]
  simp_rw [run hm hn f] at ht
  simp only [sum_const,card_range,nsmul_eq_mul] at ht
  simp only [wt,← mul_sum]
  have hp := Nat.lcm_pos hm hn
  field_simp
  linear_combination -ht
end
end Barycenter.Frequencies

-- FreqGrouped
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}
open AnalyticNumberTheory.ExponentialSums
variable {m n : ℕ}

variable {R : ℕ} {V : ℝ}

def jointMod (p : PairNat) := Nat.lcm p.1 p.2
def FewDiv (R : ℕ) (V : ℝ) := ∀ d∈Icc 1 (R^2), (d.divisors.card:ℝ)^2 ≤ V

lemma collect_cells (hV : FewDiv R V) (f : ℕ → ℝ) (hf : ∀ i,0 ≤ f i) :
    (∑ m∈Icc 1 R,∑ n∈Icc 1 R,f (Nat.lcm m n)) ≤ V * ∑ L∈Icc 1 (R^2),f L := by
  let S := Icc 1 R ×ˢ Icc 1 R
  have hm (x : PairNat) (hx : x∈S) : jointMod x ∈ Icc 1 (R^2) := by
    obtain ⟨hh,hk⟩ := mem_product.mp hx
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hh
    obtain ⟨h₃,h₄⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨Nat.lcm_pos h₁ h₃,(Nat.le_of_dvd (Nat.mul_pos h₁ h₃)
      (Nat.lcm_dvd_mul _ _)).trans (by rw [sq];exact Nat.mul_le_mul h₂ h₄)⟩
  rw [← show ∑ p∈S,f (jointMod p) = ∑ m∈Icc 1 R,∑ n∈Icc 1 R,f (Nat.lcm m n) by rw [show S = Icc 1 R ×ˢ Icc 1 R from rfl,sum_product];rfl,
      ← sum_fiberwise_of_maps_to hm,mul_sum]
  refine sum_le_sum fun L hL => ?_
  let T := S.filter fun p => jointMod p=L
  have h₀ : L ≠ 0 := (show 0<L from (mem_Icc.mp hL).1).ne'
  have hs : T ⊆ L.divisors ×ˢ L.divisors := by
    intro x hx
    have h := (mem_filter.mp hx).2
    rw [← h]
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_left _ _,by rwa [h]⟩,
      Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_right _ _,by rwa [h]⟩⟩
  have ht : (T.card:ℝ) ≤ V := by
    have hh := card_le_card hs
    rw [card_product,← sq] at hh
    exact (by exact_mod_cast hh : (T.card:ℝ) ≤ (L.divisors.card:ℝ)^2).trans (hV L hL)
  rw [sum_congr (g:=fun _ => f L) rfl (fun p hp => congrArg f (mem_filter.mp hp).2),
    sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ht (hf _)

lemma paired (hV : FewDiv R V) (f : ℂ → ℝ) (hf : ∀ z,0 ≤ f z) :
    ∑ x∈pool R,∑ y∈pool R,wt x * wt y * f (phase x*phase y) ≤
      V * ∑ p∈pool (R^2),wt p*f (phase p) := by
  simp_rw [pool_sum]
  let g := fun d : ℕ => ∑ h∈range d,wt (d,h) * f (phase (d,h))
  refine le_trans ?_ (collect_cells hV g (fun d => sum_nonneg fun i _ =>
    mul_nonneg (wt_pos _) (hf _)))
  refine le_of_eq (sum_congr rfl fun m hm => ?_)
  rw [sum_comm]
  exact sum_congr rfl fun n hn => cell (mem_Icc.mp hm).1 (mem_Icc.mp hn).1 f

end
end Barycenter.Frequencies

-- FreqChain
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}
open AnalyticNumberTheory.ExponentialSums
variable {m n : ℕ}

variable {R : ℕ} {V : ℝ}
def grouped (R : ℕ) (f : ℂ → ℝ) :=
  ∑ x∈pool R,∑ y∈pool R,wt x*wt y*f (phase x*phase y)

def twig (N R : ℕ) (z : ℂ) := grouped R fun w => ‖kernel N (z*w)‖
def mainEdge (N : ℕ) (z : ℂ) := if z=1 then 0 else ‖kernel N z‖

def chain (N R : ℕ) :=
  grouped R fun x => grouped R fun y => mainEdge N (x*y) * (twig N R x * twig N R y)

lemma pos_group (R : ℕ) {f : ℂ → ℝ} (h : ∀ z, 0 ≤ f z) : 0 ≤ grouped R f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (wt_pos _) (wt_pos _)) (h _)

lemma pos_twig (N R : ℕ) (z : ℂ) : 0 ≤ twig N R z := pos_group _ (fun _ => norm_nonneg _)
lemma pos_main (N : ℕ) (z : ℂ) : 0 ≤ mainEdge N z := by unfold mainEdge;split <;> positivity

lemma main_bound (hx : x∈pool Q) (hy : y∈pool Q) (N : ℕ) :
    mainEdge N (phase x*phase y) ≤ diff N x y := by
  unfold mainEdge
  split
  · exact diff_pos _ _ _
  next h => exact kernel_near hx hy (fun he => h (collision hx hy he)) _

lemma twig_bound (hV : FewDiv R V) (hv : 0≤V) (N : ℕ) (hx : x∈pool (R^2)) :
    twig N R (phase x) ≤ V * adj (R^2) N x := by
  refine (paired hV (fun w => ‖kernel N (phase x*w)‖) (fun _ => norm_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ hy =>
    mul_le_mul_of_nonneg_left (kernel_edge hx hy N) (wt_pos _)) hv

lemma chain_limit (N : ℕ) (hr : 1 ≤ R) (hV : FewDiv R V) (hv : 0≤V) :
    chain N R ≤ V^4*chainCost (R^2) N := by
  let f := fun x y => mainEdge N (x*y) * (twig N R x * twig N R y)
  have hf (x y : ℂ) : 0 ≤ f x y := mul_nonneg (pos_main _ _) (mul_nonneg (pos_twig _ _ _) (pos_twig _ _ _))
  refine (paired hV (fun x => grouped R (f x)) (fun x => pos_group _ (hf x))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (path (R^2) N (one_le_pow₀ hr)) (by positivity))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro x hx
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (paired hV (f (phase x)) (hf (phase x))) (wt_pos _)) hv).trans ?_
  simp only [mul_sum]
  apply sum_le_sum
  intro y hy
  have he := mul_le_mul (main_bound hx hy N) (mul_le_mul (twig_bound hV hv N hx)
    (twig_bound hV hv N hy) (pos_twig _ _ _) (mul_nonneg hv (adj_pos _ _ _)))
    (mul_nonneg (pos_twig _ _ _) (pos_twig _ _ _)) (diff_pos _ _ _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (wt_pos y)) hv) (wt_pos x)) hv).trans_eq ?_
  unfold edge
  ring

end
end Barycenter.Frequencies
#print axioms Barycenter.Frequencies.gap_inj
#print axioms Barycenter.Frequencies.bucket_bound
#print axioms Barycenter.Frequencies.diag_row
#print axioms Barycenter.Frequencies.diag_total
#print axioms Barycenter.Frequencies.off_row
#print axioms Barycenter.Frequencies.path
#print axioms Barycenter.Frequencies.kernel_edge
#print axioms Barycenter.Frequencies.phase_split
#print axioms Barycenter.Frequencies.cell
#print axioms Barycenter.Frequencies.paired
#print axioms Barycenter.Frequencies.chain_limit
