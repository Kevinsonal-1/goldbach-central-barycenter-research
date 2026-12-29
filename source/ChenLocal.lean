-- Comparison of the main terms after reflection and initial sifting.
-- Partial result. Compile ChenFourier first.
import ChenFourier

-- ChenTight
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}
open Filter AnalyticNumberTheory.AdditiveNumberTheory
variable {N L : ℕ} {Q : Finset PairNat} {c : PairNat → ℝ}

open Sifting
variable {P S U : SetN} {j D : ℕ}

lemma tight {u t z d : ℕ} {B : ℕ → SetN} {V : SetN} (r : ℕ)
    (hz : 2 ≤ z) (hd : 0 < d) (h₁ : t ≤ 2*u) (h₂ : u ≤ 20*t) (hs : 2*(d*z^100) ≤ t)
    (hb : Ok B V) (hv : ∀ l∈V,l≤z) (hc : ∀ l∈V,d.Coprime l) (hw : ∀ l,(B l).card ≤ 4) :
    (9999/10000:ℝ)*t*((dens B V:ℝ)/d) ≤ (subprogression B V u t d r).card ∧
    ((subprogression B V u t d r).card:ℝ) ≤ (10001/10000:ℝ)*t*((dens B V:ℝ)/d) := by
  let W := dens B V / d
  have hctrl := full_control B z _ hz hb hv (fun l _ => hw l)
  have e (N : ℕ) (hn : t≤2*N) :
      1048576 * |((Pool N d r B V).card : ℚ) - (N:ℚ)*W| ≤ (N:ℚ)*W := by
    have hh : d*z^80*(z^2)^10 ≤ N := by rw [← pow_mul,mul_assoc,← pow_add]; exact Nat.le_of_mul_le_mul_left (hs.trans hn) (by decide)
    have hu := (hctrl 10 N d r hd hc hh).2
    rw [show (N:ℚ)*W=mainTerm N d B V by unfold W mainTerm Sifting.dens; ring]
    norm_num [Sifting.err] at hu ⊢
    exact hu
  have h₀ : 0 ≤ W := div_nonneg (dens_bounds hb).1 (by positivity)
  have he : (u:ℚ) ≤ 20*t := by exact_mod_cast h₂
  have ht : (1:ℚ) ≤ t := by exact_mod_cast (show 1 ≤ t from
    (show 0 < 2*(d*z^100) by positivity).trans_le hs)
  have hsub : Pool (u+1) d r B V ⊆ Pool (u+t+1) d r B V := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
  have hq : (9999/10000:ℚ)*t*W ≤ ((subprogression B V u t d r).card:ℚ) ∧
      ((subprogression B V u t d r).card:ℚ) ≤ (10001/10000:ℚ)*t*W := by
    have e₁ := e (u+1) (by omega)
    have e₂ := e (u+t+1) (by omega)
    rw [subprogression,card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)]
    push_cast at e₁ e₂
    have ha := mul_le_mul_of_nonneg_right he h₀
    have hb' := mul_le_mul_of_nonneg_right ht h₀
    generalize ((Pool (u+1) d r B V).card:ℚ)=a at *
    generalize ((Pool (u+t+1) d r B V).card:ℚ)=b at *
    constructor <;> linarith only [e₁,e₂,ha,hb',h₀,le_abs_self (a-(u+1)*W),
      neg_le_abs (a-(u+1)*W),le_abs_self (b-(u+t+1)*W),neg_le_abs (b-(u+t+1)*W)]
  unfold W at hq
  have hh := And.intro ((Rat.cast_le (K:=ℝ)).mpr hq.1) ((Rat.cast_le (K:=ℝ)).mpr hq.2)
  push_cast at hh
  exact hh

end
end Barycenter.Chen

-- ChenAtom
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}
open Filter AnalyticNumberTheory.AdditiveNumberTheory
variable {N L : ℕ} {Q : Finset PairNat} {c : PairNat → ℝ}

open Sifting
variable {P S U : SetN} {j D : ℕ}

def atom (u t m y b j : ℕ) (S U : SetN) :=
  (eligible u t m y b S U).filter fun i => i ≡ m [MOD j]

lemma atom_progression (hs : S ⊆ b.primesLE) (hu : U ⊆ b.primesLE)
    (hj : ∀ l∈b.primesLE,j.Coprime l)
    {r : ℕ} (hr : r∈atom u t m y b j S U) :
    atom u t m y b j S U =
      subprogression (holes m y S) (b.primesLE \ U) u t (modP U*j) r := by
  have hu' : (modP U).Coprime j := Nat.coprime_prod_left_iff.mpr fun i hi => (hj i (hu hi)).symm
  obtain ⟨hr₁,hr₂⟩ := mem_filter.mp hr
  rw [atom,cell_progression hs hu hr₁]
  ext q
  rw [mem_filter,subprogression_iff,subprogression_iff,← hu'.lcm_eq_mul,
    ← Nat.modEq_and_modEq_iff_modEq_lcm]
  have he : q ≡ m [MOD j] ↔ q ≡ r [MOD j] := ⟨fun h => h.trans hr₂.symm,fun h => h.trans hr₂⟩
  rw [he]
  tauto

lemma atom_est (hc : Clean m y) (hb : 2 ≤ b) (ht : t ≤ 2*u) (ht' : u ≤ 20*t)
    (hsize : 2*(modP U*j*b^100) ≤ t) (hs : S ⊆ b.primesLE) (hu : U ⊆ b.primesLE)
    (hp : 0 < j) (hj : ∀ l∈b.primesLE,j.Coprime l)
    {r : ℕ} (hr : r∈atom u t m y b j S U) :
    9999/10000*t*LocalFourth.ratio m y b S U/j ≤ ((atom u t m y b j S U).card:ℝ) ∧
    ((atom u t m y b j S U).card:ℝ) ≤ 10001/10000*t*LocalFourth.ratio m y b S U/j := by
  have hU : Triple.pure U := fun l hl => (Nat.mem_primesLE.mp (hu hl)).2
  rw [atom_progression hs hu hj hr]
  have he := tight r hb (Nat.mul_pos (mod_pos hU) hp) ht ht' hsize
    (holes_ok hc S (valid_pure b U)) (fun _ h => (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).1)
    (fun l h => (prime_disjoint hu l h).mul_left (hj l (mem_sdiff.mp h).1)) (holes_bound m y S)
  rw [Nat.cast_mul] at he
  unfold LocalFourth.ratio
  simp only [div_eq_mul_inv,mul_inv_rev] at he ⊢
  constructor
  · exact le_trans (le_of_eq (by ring)) he.1
  exact he.2.trans_eq (by ring)
end
end Barycenter.Chen

-- ChenFactor
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}
open Filter AnalyticNumberTheory.AdditiveNumberTheory
variable {N L : ℕ} {Q : Finset PairNat} {c : PairNat → ℝ}

open Sifting
variable {P S U : SetN} {j D : ℕ}

lemma ratio_pos (hc : Clean m y) (b : ℕ) (S U : SetN) : 0 ≤ LocalFourth.ratio m y b S U :=
  div_nonneg (by exact_mod_cast (dens_bounds (holes_ok hc S (valid_pure b U))).1) (by positivity)

lemma atom_more (hc : Clean m y) (hb : 2 ≤ b) (ht : t ≤ 2*u) (ht' : u ≤ 20*t)
    (hsize : 2*(D*j*b^101) ≤ t) (hp : 0 < j) (hj : ∀ l∈b.primesLE,j.Coprime l)
    (hs : S ⊆ b.primesLE) (hu : U ⊆ b.primesLE) (hm : modP U ≤ D)
    {l : ℕ} (hl : l∈b.primesLE) (hn : l∉U) (hh : 64 < l) :
    ((atom u t m y b j S (insert l U)).card:ℝ) ≤ rate l*((atom u t m y b j S U).card:ℝ) := by
  have hr : 0 ≤ rate l := by unfold rate;positivity
  by_cases he : (atom u t m y b j S (insert l U)).Nonempty
  · obtain ⟨r,hr'⟩ := he
    have hr₀ : r∈atom u t m y b j S U := by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hr'
      obtain ⟨h,ha,hb,hf⟩ := mem_filter.mp h₁
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨h,ha,hb,fun i hi => hf i (mem_insert_of_mem hi)⟩,h₂⟩
    have h₅ : 2*(modP U*j*b^100) ≤ t :=
      le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hm)
        (Nat.pow_le_pow_right (by omega) (by decide : 100≤101)))) hsize
    have h₆ : 2*(modP (insert l U)*j*b^100) ≤ t := by
      rw [show modP (insert l U) = l * modP U from prod_insert hn]
      refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mem_primesLE.mp hl).1 hm)))) ?_
      rw [show b*D*j*b^100=D*j*b^101 by ring]
      exact hsize
    have e₁ := (atom_est hc hb ht ht' h₅ hs hu hp hj hr₀).1
    have e₂ := (atom_est hc hb ht ht' h₆ hs (insert_subset hl hu) hp hj hr').2
    refine e₂.trans (le_trans ?_ (mul_le_mul_of_nonneg_left e₁ hr))
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h₁ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (ratio_pos hc b S (insert l U))
    have h₂ := mul_nonneg hr (mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (ratio_pos hc b S U))
    linarith only [h₁,h₂,new_factor (t:=t) (S:=S) hc hl hn hh]
  rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
  positivity
end
end Barycenter.Chen

-- ChenTurn
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}
open Filter AnalyticNumberTheory.AdditiveNumberTheory
variable {N L : ℕ} {Q : Finset PairNat} {c : PairNat → ℝ}

open Sifting
variable {P S U : SetN} {j D : ℕ}

def lowerEnd (t u y : ℕ) := y-u-t-1
lemma reverse_window (h : Triple.box t u m y) :
    t ≤ 2*lowerEnd t u y ∧ lowerEnd t u y ≤ 20*t ∧ u+t < y := by
  unfold Triple.box at h
  unfold lowerEnd
  omega

lemma swapped_sum (h : Triple.box t u m y) (f : ℕ → ℝ) :
    ∑ i∈Triple.segment t u, f (y-i) =
      ∑ r∈Triple.segment t (lowerEnd t u y), f r := by
  have hy := (reverse_window h).2.2
  apply sum_bij' (fun i _ => y-i) (fun r _ => y-r)
  · intro i hi;rw [Triple.segment,mem_Ioc] at hi ⊢;unfold lowerEnd;omega
  · intro r hr;rw [Triple.segment,mem_Ioc] at hr ⊢;unfold lowerEnd at hr;omega
  · intro i hi;rw [Triple.segment,mem_Ioc] at hi;omega
  · intro r hr;rw [Triple.segment,mem_Ioc] at hr;unfold lowerEnd at hr;omega
  intro i _
  rfl

lemma clean_factor {x : PairNat} (hb : b ≤ z) (hx : x∈region t z w) :
    ∀ l∈b.primesLE,(factor x).Coprime l := by
  obtain ⟨hp,hq,hz,hw,hw',_⟩ := region_facts hx
  intro l hl
  obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hl
  exact ((Nat.coprime_primes hp h₂).mpr (by omega)).mul_left
    ((Nat.coprime_primes hq h₂).mpr (by omega))

lemma dilate_rough (hj : ∀ l∈b.primesLE,j.Coprime l) (n : ℕ) :
    ‖dilate j (rwgt b.primesLE) n‖ = ‖rwgt b.primesLE n‖ * test (j∣n) := by
  by_cases hd : j∣n
  · have he : avoid b.primesLE (n/j) ↔ avoid b.primesLE n := by
      constructor
      · intro h l hl hv
        rw [← Nat.mul_div_cancel' hd] at hv
        exact h l hl ((hj l hl).symm.dvd_of_dvd_mul_left hv)
      intro h l hl hv
      exact h l hl (dvd_trans hv (Nat.div_dvd_of_dvd hd))
    simp [dilate,rwgt,he,test,hd]
  simp [dilate,test,hd]

lemma reflected_test (h : Triple.box t u m y) (hi : i∈Triple.segment t u)
    (S U : SetN) :
    validHit 0 (m-i) S U ↔ validHit y (m+(y-i)) S U := by
  have he := inside h hi
  have ht (l : ℕ) : m-i ≡ 0 [MOD l] ↔ m+(y-i) ≡ y [MOD l] := by
    rw [show m+(y-i)=(m-i)+y by omega]
    constructor
    · intro hv;simpa using hv.add_right y
    intro hv
    exact Nat.ModEq.add_right_cancel' y (by simpa using hv)
  simp only [validHit,ht]
end
end Barycenter.Chen

-- ChenExpand
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}
open Filter AnalyticNumberTheory.AdditiveNumberTheory
variable {N L : ℕ} {Q : Finset PairNat} {c : PairNat → ℝ}

open Sifting
variable {P S U : SetN} {j D : ℕ}

lemma node_face (h : Triple.box t u m y) (hi : i∈Triple.segment t u)
    (hj : ∀ l∈b.primesLE,j.Coprime l) (S U : SetN) :
    ‖rwgt b.primesLE i‖*‖rwgt b.primesLE (y-i)‖*‖dilate j (rwgt b.primesLE) (m-(y-i))‖ *
        test (validHit 0 (m-i) S U) =
    test ((LocalFourth.admissible m y b (y-i) ∧ validHit y (m+(y-i)) S U) ∧ y-i ≡ m [MOD j]) := by
  have hx := inside h hi
  have he := congrArg norm (model_cast (z:=b) hx.2.2.2.2.2.2.1.le (Nat.sub_le y i))
  rw [Complex.norm_real,Real.norm_eq_abs,modelWeight,abs_of_nonneg (test_pos _),norm_mul,
    norm_mul,Nat.sub_sub_self hx.2.2.1.le] at he
  rw [dilate_rough hj,reflected_test h hi,← test_mul,← test_mul,he,
    Nat.modEq_iff_dvd' hx.2.2.2.2.2.2.1.le]
  ring

lemma atom_sum (h : Triple.box t u m y) (hj : ∀ l∈b.primesLE,j.Coprime l) (S U : SetN) :
    ∑ i∈Triple.segment t u,‖rwgt b.primesLE i‖*‖rwgt b.primesLE (y-i)‖*
      ‖dilate j (rwgt b.primesLE) (m-(y-i))‖ * test (validHit 0 (m-i) S U) =
    ((atom (lowerEnd t u y) t m y b j S U).card:ℝ) := by
  let f := fun r => test ((LocalFourth.admissible m y b r ∧ validHit y (m+r) S U) ∧ r ≡ m [MOD j])
  refine (sum_congr rfl fun i hi => node_face h hi hj S U).trans ((swapped_sum h f).trans ?_)
  unfold atom eligible
  rw [filter_filter,← nsmul_one,← sum_const,sum_filter]
  refine sum_congr rfl fun r _ => ?_
  unfold f test
  split_ifs <;> rfl

theorem atom_expand (h : Triple.box t u m y) (ht : 400^4 ≤ t) (hb : b ≤ z) (S U : SetN) :
    (highMass ht u m y z w (rwgt b.primesLE)).val S U =
      ∑ x∈region t z w,ratio t x*((atom (lowerEnd t u y) t m y b (factor x) S U).card:ℝ) := by
  simp only [highMass,measured,node,empty_union,raised,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← atom_sum h (clean_factor hb hx),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring
end
end Barycenter.Chen

-- ChenModel
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}
open Filter AnalyticNumberTheory.AdditiveNumberTheory
variable {N L : ℕ} {Q : Finset PairNat} {c : PairNat → ℝ}

open Sifting
variable {P S U : SetN} {j D : ℕ}

def fits (t D b : ℕ) := 400*(2*D*b^101)^3 ≤ t

lemma fits_prod (h : fits t D b) (hj : j^3 ≤ (20*t)^2) : 2*(D*j*b^101) ≤ t := by
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (Nat.zero_le t)
  calc
    _ = (2*D*b^101)^3*j^3 := by ring
    _ ≤ (2*D*b^101)^3*(20*t)^2 := Nat.mul_le_mul_left _ hj
    _ = (400*(2*D*b^101)^3)*t^2 := by ring
    _ ≤ t*t^2 := Nat.mul_le_mul_right _ h
    _ = t^3 := by ring

theorem model_good (h : Triple.box t u m y) (hc : Clean m y) (ht : 400^4 ≤ t)
    (hb : 2 ≤ b) (hz : b ≤ z) (hf : fits t D b) (hp : P ⊆ b.primesLE) :
    Good (highMass ht u m y z w (rwgt b.primesLE)) P D := by
  intro S U hs hu _ hm l hl _ hn hh
  obtain ⟨ht₁,ht₂,_⟩ := reverse_window h
  rw [atom_expand h ht hz,atom_expand h ht hz,mul_sum]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨_,_,_,_,_,hj,hj'⟩ := region_facts hx
  rw [mul_left_comm (rate l)]
  exact mul_le_mul_of_nonneg_left (atom_more hc hb ht₁ ht₂ (fits_prod hf hj') hj
    (clean_factor hz hx) (hs.trans hp) (hu.trans hp) hm (hp hl) hn hh) (ratio_range ht hx).1

lemma fits_one (h : fits t D b) (hd : 1 ≤ D) (hb : 1 ≤ b) (hj : j^3 ≤ (20*t)^2) :
    2*(modP ∅*j*b^100) ≤ t := by
  rw [show modP ∅=1 from prod_empty]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hd)
    (Nat.pow_le_pow_right hb (by decide : 100≤101)))) (fits_prod h hj)

lemma model_top (h : Triple.box t u m y) (hc : Clean m y) (ht : 400^4 ≤ t)
    (hb : 2 ≤ b) (hz : b ≤ z) (hf : fits t D b) (hd : 1 ≤ D) (hp : P ⊆ b.primesLE) :
    (highMass ht u m y z w (rwgt b.primesLE)).val P ∅ ≤
    (10001/10000*t*LocalFourth.ratio m y b P ∅)*fuel (region t z w) (ratio t) := by
  obtain ⟨ht₁,ht₂,_⟩ := reverse_window h
  rw [atom_expand h ht hz,fuel,mul_sum]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨_,_,_,_,_,hj,hj'⟩ := region_facts hx
  rw [← mul_div_assoc,mul_comm _ (ratio t x),mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (ratio_range ht hx).1
  by_cases he : (atom (lowerEnd t u y) t m y b (factor x) P ∅).Nonempty
  · obtain ⟨r,hr⟩ := he
    exact (atom_est hc hb ht₁ ht₂ (fits_one hf hd (by omega) hj') hp (empty_subset _)
      hj (clean_factor hz hx) hr).2
  rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
  have h₀ := ratio_pos hc b P ∅
  positivity
end
end Barycenter.Chen

-- ChenSharp
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}
open Filter AnalyticNumberTheory.AdditiveNumberTheory
variable {N L : ℕ} {Q : Finset PairNat} {c : PairNat → ℝ}

open Sifting
variable {P S U : SetN} {j D : ℕ}

lemma base_low (hc : Clean m y) (hb : 2 ≤ b) (ht : t ≤ u) (ht' : u ≤ 12*t)
    (hsize : 2*b^100 ≤ t) (hp : P ⊆ b.primesLE) :
    9999/10000*t*LocalFourth.ratio m y b P ∅ ≤ (cell u t m y b).val P ∅ := by
  have hok := holes_ok hc P (show Triple.pure b.primesLE from fun _ h => (Nat.mem_primesLE.mp h).2)
  rw [cell_card,cell_empty hp]
  have hi := (tight (z:=b) 0 hb (by decide : 0<1) (by omega : t ≤ 2*u) (by omega : u ≤ 20*t)
    (by simpa using hsize) hok (fun _ h => (Nat.mem_primesLE.mp h).1)
    (by simp) (holes_bound m y P)).1
  simpa only [LocalFourth.ratio,sdiff_empty,modP,prod_empty] using hi

lemma sharpen (X Y : Mass) (g : Good Y P D) {v : ℕ} (hv : 2 ≤ v)
    (hp : P ⊆ v.primesLE) (hd : v^142 ≤ D) :
    9999/10000*Y.val P ∅ ≤ X.val P ∅ + remain X Y D P ∅ ∧
    X.val P ∅ ≤ 10001/10000*Y.val P ∅ + remain X Y D P ∅ := by
  have he := all_levels X Y g v P hv (fun _ hl => (Nat.mem_primesLE.mp (hp hl)).2)
    (fun _ hl => (Nat.mem_primesLE.mp (hp hl)).1) (Subset.refl _) 7 ∅
    (empty_subset _) (disjoint_empty_right _) (by
      rw [show modP ∅=1 from prod_empty,one_mul,← pow_mul,← pow_add]
      exact hd)
  unfold Weigh.err at he
  constructor
  · linarith only [he,neg_le_abs (X.val P ∅-Y.val P ∅),Y.pos P ∅]
  linarith only [he,le_abs_self (X.val P ∅-Y.val P ∅),Y.pos P ∅]
end
end Barycenter.Chen

-- ChenRelative
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}
open Filter AnalyticNumberTheory.AdditiveNumberTheory
variable {N L : ℕ} {Q : Finset PairNat} {c : PairNat → ℝ}

open Sifting
variable {P S U : SetN} {j D : ℕ}

lemma fuel_pos (ht : 400^4 ≤ t) (z w : ℕ) : 0 ≤ fuel (region t z w) (ratio t) :=
  sum_nonneg fun _ hx => div_nonneg (ratio_range ht hx).1 (by positivity)

lemma fits_info (ht : 400^4 ≤ t) (hb : 2 ≤ b) (hD : 1 ≤ D) (hf : fits t D b) :
    D*b^89 ≤ t ∧ 2*b^100 ≤ t := by
  have hh := fits_prod (j:=1) hf (by
    rw [one_pow]
    exact one_le_pow₀ (by omega))
  rw [mul_one] at hh
  refine ⟨le_trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by omega)
    (by decide : 89≤101))) ((Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans hh),?_⟩
  refine le_trans (Nat.mul_le_mul_left 2 ?_) hh
  exact (Nat.pow_le_pow_right (by omega) (by decide : 100≤101)).trans (Nat.le_mul_of_pos_left _ hD)

lemma price_compare (h : Triple.box t u m y) (hc : Clean m y) (ht : 400^4 ≤ t)
    (hl : 10000 ≤ log t) (hb : 2 ≤ b) (hz : b ≤ z)
    (hf : fits t D b) {v : ℕ} (hv : 2 ≤ v) (hv' : v ≤ b) (hd : v^142 ≤ D)
    (w : ℕ) :
    let P := v.primesLE
    let X := highMass ht u m y z w (pwgt b)
    let Y := highMass ht u m y z w (rwgt b.primesLE)
    price b t * swRow t u m y b z w P ≤
      1002/1000*fuel (region t z w) (ratio t) *
        ((trueMass u t m y b).val P ∅ + sectionBudget t u b D m y) +
      1001/1000*remain X Y D P ∅ := by
  let P := v.primesLE
  have hD : 1 ≤ D := (one_le_pow₀ (by omega : 1 ≤ v)).trans hd
  obtain ⟨h₁,h₂⟩ := fits_info ht hb hD hf
  have hp : P ⊆ b.primesLE := Nat.primesLE_mono hv'
  have h₀ := h
  unfold Triple.box at h₀
  have hu : t ≤ u := by omega
  have hu' : u ≤ 12*t := by omega
  have ll := base_low hc hb hu hu' h₂ hp
  have hh := (sharpen (trueMass u t m y b) _
    (cell_good hc hb hu hu' h₁ hp) hv (Subset.refl _) hd).1
  have he := budget_bound (D:=D) (z:=b) h (show Triple.pure P from
    fun _ hx => (Nat.mem_primesLE.mp (hp hx)).2)
  have h₃ := hh.trans (add_le_add_right he _)
  have hh' := (sharpen (highMass ht u m y z w (pwgt b)) _
    (model_good (w:=w) h hc ht hb hz hf hp) hv (Subset.refl _) hd).2
  have htop := model_top (w:=w) h hc ht hb hz hf hD hp
  have hprice := price_line h ht hl b z w P
  have h4 := fuel_pos ht z w
  have h5 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (ratio_pos hc b P ∅)
  dsimp only
  linarith only [hprice,hh',htop,mul_le_mul_of_nonneg_right ll h4,
    mul_le_mul_of_nonneg_right h₃ h4,mul_nonneg h5 h4]
end
end Barycenter.Chen

-- ChenRelativeBoard
namespace Barycenter.Chen
open Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s x y v t : ℝ}
open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
variable {z w m y i b u n : ℕ}
variable {t A : ℕ} {F : Finset (ℕ × ℕ)}
open Filter AnalyticNumberTheory.AdditiveNumberTheory
variable {N L : ℕ} {Q : Finset PairNat} {c : PairNat → ℝ}

open Sifting
variable {P S U : SetN} {j D : ℕ}

theorem relative_board (h : Board t u F) (ht : 400^4 ≤ t) (hl : 10000 ≤ log t)
    (hu : t ≤ u) (hu' : u ≤ 12*t) (hw : Wide t A b)
    (hz : b ≤ z) (hf : fits t D b) {v : ℕ} (hv : 2 ≤ v) (hv' : v ≤ b)
    (hd : v^142 ≤ D) (hQ : fuel (region t z w) (ratio t) ≤ 1) :
    price b t * (switched h b z w).raw.val v.primesLE ∅ ≤
      1002/1000*fuel (region t z w) (ratio t) *
        ((boardPlane h b).raw.val v.primesLE ∅ + (D:ℝ)^2*unitPrice t A) +
      1001/1000*((D:ℝ)^2*widePrice t A) := by
  have hb : 2 ≤ b := hv.trans hv'
  have hD : 1 ≤ D := (one_le_pow₀ (by omega : 1 ≤ v)).trans hd
  have h₀ := (fits_info ht hb hD hf).1
  have hb' : b^88 ≤ t := (Nat.pow_le_pow_right (by omega) (by decide : 88≤89)).trans
    ((Nat.le_mul_of_pos_left _ hD).trans h₀)
  have hD' : D ≤ t := (Nat.le_mul_of_pos_right _ (by positivity : 0<b^89)).trans h₀
  have h₁ := total_budget (to_ready hw hb') hu hu' hD' F h.in_grid
  have h₂ := remain_sum h ht hw hb' hQ hu hu' hD' (show Triple.pure v.primesLE from
    fun _ hx => (Nat.mem_primesLE.mp hx).2)
  have h₃ := sum_le_sum (s:=F) fun x hx =>
    price_compare (h x hx).1 (h x hx).2 ht hl hb hz hf hv hv' hd w
  simp only [sum_add_distrib,← mul_sum] at h₃
  rw [sw_full,full_any]
  have h₄ := fuel_pos ht z w
  exact h₃.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right h₁ _) (by positivity))
    (mul_le_mul_of_nonneg_left h₂ (by norm_num)))

end
end Barycenter.Chen
#print axioms Barycenter.Chen.tight
#print axioms Barycenter.Chen.atom_est
#print axioms Barycenter.Chen.atom_more
#print axioms Barycenter.Chen.swapped_sum
#print axioms Barycenter.Chen.atom_expand
#print axioms Barycenter.Chen.model_good
#print axioms Barycenter.Chen.model_top
#print axioms Barycenter.Chen.base_low
#print axioms Barycenter.Chen.sharpen
#print axioms Barycenter.Chen.price_compare
#print axioms Barycenter.Chen.relative_board
