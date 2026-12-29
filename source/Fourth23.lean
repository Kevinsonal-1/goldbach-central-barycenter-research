-- Three primes and one integer with Omega at most 23, outside a common exceptional set.
-- Partial result. Compile FourthBounded first.
import FourthBounded

-- WeightBand
namespace Barycenter.Weighted
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

open scoped Topology
def c₀ : ℝ := 1001/1000
def From (a : ℝ) := ∀ b : ℝ, a ≤ b → Chebyshev.theta b ≤ c₀*b

lemma eventually_from : ∀ᶠ a : ℕ in atTop, From a := by
  have h := Chebyshev.tendsto_theta_div_atTop.eventually
    (gt_mem_nhds (show 1 < c₀ by unfold c₀; norm_num))
  obtain ⟨r,hr⟩ := eventually_atTop.mp h
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop r,
    eventually_ge_atTop (1:ℕ)] with a ha h₁ b hb
  have hp : (0:ℝ)<a := by exact_mod_cast h₁
  have h₂ : Chebyshev.theta b / b < c₀ := hr b (ha.trans hb)
  exact ((div_lt_iff₀ (hp.trans_le hb)).mp h₂).le

noncomputable def allowance (a b mass : ℝ) : ℝ :=
  c₀ * (1/log a + log (log b) - log (log a)) +
    (mass-c₀*b)/(b*log b)

lemma advance {a b c mass : ℝ} (hb : 1 < b) (hbc : b ≤ c) (hm : mass ≤ c₀*b) :
    allowance a b mass ≤ allowance a c mass := by
  have hb' : 0 < b := by linarith
  have hc' : 0 < c := by linarith
  have hlb := log_pos hb
  have hl := Real.log_le_log hb' hbc
  have h₁ : (mass-c₀*b)/(b*log b) ≤ (mass-c₀*b)/(c*log c) := by
    rw [div_le_div_iff₀ (by positivity) (by have := log_pos (hb.trans_le hbc); positivity)]
    exact mul_le_mul_of_nonpos_left (mul_le_mul hbc hl hlb.le hc'.le) (sub_nonpos.mpr hm)
  have h₂ := mul_le_mul_of_nonneg_left (Sifting.log_progress hb hbc) (show 0≤c₀ by unfold c₀; norm_num)
  unfold allowance
  rw [← mul_div_assoc] at h₂
  rw [show (mass-c₀*c)/(c*log c) =
    (mass-c₀*b)/(c*log c) - c₀*(c-b)/(c*log c) by ring]
  linarith

lemma theta_bound (T : Finset ℕ) {b : ℝ} (hb : Chebyshev.theta b ≤ c₀*b)
    (hs : ∀ l ∈ T, Nat.Prime l) (hu : ∀ l ∈ T, (l:ℝ) ≤ b) :
    ∑ l ∈ T, log (l:ℝ) ≤ c₀*b := by
  apply le_trans _ hb
  rw [Chebyshev.theta_eq_sum_primesLE]
  apply sum_le_sum_of_subset_of_nonneg
  · intro l hl
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hu l hl),hs l hl⟩
  · intro l hl _
    exact log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hl).2.one_lt.le)

lemma abel (T : Finset ℕ) {a b : ℝ} (hfrom : From a) (ha : 1 < a) (hab : a ≤ b)
    (hs : ∀ l ∈ T, Nat.Prime l) (hl : ∀ l ∈ T, a ≤ (l:ℝ)) (hu : ∀ l ∈ T, (l:ℝ) ≤ b) :
    ∑ l ∈ T, (1:ℝ)/l ≤ allowance a b (∑ l ∈ T, log (l:ℝ)) := by
  induction T using Finset.induction_on_max generalizing b with
  | empty =>
    simp only [sum_empty]
    refine le_trans ?_ (advance ha hab (show 0 ≤ c₀*a from
      mul_nonneg (show 0≤c₀ by unfold c₀; norm_num) (by linarith)))
    have := log_pos ha
    have : 0 < a := by linarith
    unfold allowance
    field_simp
    linarith
  | insert l T hlt ih =>
    have hn : l ∉ T := fun h => (lt_irrefl _) (hlt l h)
    have h₁ := hl l (mem_insert_self _ _)
    have h₂ := hu l (mem_insert_self _ _)
    have h₃ := ha.trans_le h₁
    have h₄ : ∀ i ∈ insert l T, (i:ℝ) ≤ l := by
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact le_rfl
      exact_mod_cast (hlt i h).le
    specialize ih h₁ (fun i hi => hs i (mem_insert_of_mem hi))
      (fun i hi => hl i (mem_insert_of_mem hi)) (fun i hi => h₄ i (mem_insert_of_mem hi))
    refine le_trans ?_ (advance h₃ h₂ (theta_bound _ (hfrom _ h₁) hs h₄))
    rw [sum_insert hn,sum_insert hn]
    have h₅ : 0 < (l:ℝ) := by linarith
    have h₆ := log_pos h₃
    refine le_trans (add_le_add_right ih _) ?_
    unfold allowance
    apply le_of_eq
    field_simp
    ring

lemma medium {a k : ℕ} (T : Finset ℕ) (ha : 2 ≤ a) (hf : From a) (hl : 1000 ≤ log a)
    (hk : 1 ≤ k) (hs : ∀ l∈T, Nat.Prime l) (low : ∀ l∈T,a ≤ l) (hi : ∀ l∈T,l ≤ a^k) :
    ∑ l∈T,(1:ℝ)/l ≤ c₀*(1/1000 + log k) := by
  let b := ((a^k:ℕ):ℝ)
  have h₁ : (1:ℝ)<a := by exact_mod_cast ha
  have h₂ : (a:ℝ) ≤ b := by unfold b; exact_mod_cast Nat.le_self_pow (by omega : k ≠ 0) a
  have h₃ : ∀ l∈T,(l:ℝ) ≤ b := fun l h => by unfold b; exact_mod_cast hi l h
  have hh := abel T hf h₁ h₂ hs (fun l h => by exact_mod_cast low l h) h₃
  have ht := theta_bound T (hf b h₂) hs h₃
  have hp := Real.log_pos (h₁.trans_le h₂)
  have hbp : 0 < b := by linarith
  have hr := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (mul_nonneg hbp.le hp.le)
  have he : log (log b) = log k + log (log a) := by
    unfold b
    rw [Nat.cast_pow,Real.log_pow,Real.log_mul (by positivity) (Real.log_pos h₁).ne']
  have hw : 1/log a ≤ 1/1000 := one_div_le_one_div_of_le (by norm_num) hl
  unfold allowance at hh
  unfold c₀ at hh ⊢
  unfold c₀ at hr
  linarith


def band (w : ℕ) := (w^2304).primesLE \ w.primesLE
lemma band_info {p : ℕ} (h : p∈band w) : p.Prime ∧ w < p ∧ p ≤ w^2304 := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
  obtain ⟨h₃,h₄⟩ := Nat.mem_primesLE.mp h₁
  exact ⟨h₄,lt_of_not_ge (fun he => h₂ (Nat.mem_primesLE.mpr ⟨he,h₄⟩)),h₃⟩

lemma log2304 : log 2304 ≤ 31/4 := by
  rw [show (2304:ℝ)=2^8*3^2 by norm_num,Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow,Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]

lemma band_mass (hw : 16 ≤ w) (hf : From w) (hl : 1000 ≤ log w) :
    ∑ l∈band w,1/(l:ℝ) ≤ 39/5 := by
  refine (medium (a:=w) (k:=2304) _ (by omega) hf hl (by decide)
    (fun _ hi => (band_info hi).1) (fun _ hi => (band_info hi).2.1.le)
    (fun _ hi => (band_info hi).2.2)).trans ?_
  unfold c₀
  push_cast
  linarith [log2304]

lemma squares (hw : 16 ≤ w) : ∑ l∈band w,1/((l:ℝ)*l) ≤ 1/(w:ℝ) := by
  let v := w/2*2
  have hv : 14 ≤ v := by unfold v; omega
  have hs := Sifting.square_sum (band w) hv (by unfold v;omega)
    (fun _ hi => (band_info hi).1) (fun i hi => by have := (band_info hi).2.1;unfold v;omega)
  rw [← Rat.cast_le (K:=ℝ)] at hs
  push_cast at hs
  refine hs.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
  exact_mod_cast (show w≤2*v by unfold v;omega)

end
end Barycenter.Weighted

-- WeightScore
namespace Barycenter.Weighted
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}


def productM (X : Mass) := productModel _ (X.pos ∅ ∅)
def errTotal (X : Mass) (P : SetN) (E : ℕ) := remain X (productM X) E P ∅
def scorer (X : Mass) (P : SetN) (w : ℕ) := 8*X.val P ∅ - ∑ l∈band w,X.val P {l}

lemma bundled (X Y : Mass) (E : ℕ) (hd : Disjoint P T) :
    ∑ l∈T,remain X Y E P {l} ≤ remain X Y E (P∪T) ∅ := by
  let g := fun x : ℕ × SetN => insert x.1 x.2
  let S := T ×ˢ P.powerset
  have hi : Set.InjOn g S := by
    rintro ⟨p,U⟩ hx ⟨q,V⟩ hy he
    obtain ⟨hp,hu⟩ := mem_product.mp hx
    obtain ⟨hq,hv⟩ := mem_product.mp hy
    have hu' : U ⊆ P := mem_powerset.mp hu
    have hv' : V ⊆ P := mem_powerset.mp hv
    change p∈T at hp
    change q∈T at hq
    change insert p U=insert q V at he
    have hpv : p∉V := fun h => disjoint_left.mp hd (hv' h) hp
    have hpu : p∉U := fun h => disjoint_left.mp hd (hu' h) hp
    have hpq : p=q := (mem_insert.mp (he ▸ mem_insert_self p U : p∈insert q V)).resolve_right hpv
    subst q
    have he' := congrArg (fun A : SetN => A.erase p) he
    simp [hpu,hpv] at he'
    rw [he']
  have hs : S.image g ⊆ (P∪T).powerset := by
    intro V hv
    obtain ⟨⟨p,U⟩,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨hp,hu⟩ := mem_product.mp hu
    exact mem_powerset.mpr (insert_subset (mem_union_right P hp)
      ((mem_powerset.mp hu).trans subset_union_left))
  unfold remain
  simp only [empty_union]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by
    unfold cost Weigh.err;split <;> positivity))
  rw [sum_image hi]
  unfold S
  rw [sum_product]
  simp only [g,singleton_union]
  exact le_rfl

lemma scorer_lower (X : Mass) (hP : P ⊆ w.primesLE) (hlo : ∀ i∈P,16 < i)
    (hw : 16 ≤ w) (hf : From w) (hl : 1000 ≤ log w) (he : w^2440 ≤ E) :
    X.val ∅ ∅/(270*(log w)^4) ≤ scorer X P w + 9*errTotal X (P∪band w) E := by
  let Y := productM X
  let D := P∪band w
  let L := X.val ∅ ∅ * localDensity P
  have h₀ := real_density P
  have hp : pure P := fun i hi => (Nat.mem_primesLE.mp (hP hi)).2
  have hi (i : ℕ) (hi : i∈P) := (Nat.mem_primesLE.mp (hP hi)).1
  have hd : Disjoint P (band w) := disjoint_left.mpr fun i h h' => (band_info h').2.1.not_ge (hi i h)
  have hg := all_levels X Y (product_good (X.pos ∅ ∅) D E) w P (by omega) hp hi (show P ⊆ D from subset_union_left)
  have calcM (U : SetN) (hu : U ⊆ D) (hdis : Disjoint P U) (hm : modP U ≤ w^2304) :
      256*(|X.val P U-L/(modP U:ℝ)|-remain X Y E P U) ≤ L/(modP U:ℝ) := by
    have hs : modP U*w^128*(w^2)^4 ≤ E := by
      rw [← pow_mul,mul_assoc,← pow_add]
      exact (Nat.mul_le_mul_right _ hm).trans (by rw [← pow_add];exact he)
    have h := hg 4 U hu hdis hs
    simpa only [Weigh.err,Y,productM,productModel,ite_eq_left hdis,L,show (4:ℝ)^4=256 by norm_num] using h
  have hL := mul_nonneg (X.pos ∅ ∅) h₀
  have hm (l : ℕ) (h : l∈band w) :
      X.val P {l} ≤ 257/256*L*(1/(l:ℝ))+remain X Y E P {l} := by
    have hh := calcM {l} (singleton_subset_iff.mpr (mem_union_right _ h))
      (Disjoint.mono_right (singleton_subset_iff.mpr h) hd) (by simpa [modP] using (band_info h).2.2)
    simp only [modP,prod_singleton] at hh
    rw [show 257/256*L*(1/(l:ℝ))=257/256*(L/l) by ring]
    linarith [le_abs_self (X.val P {l}-L/l)]
  have hsum := sum_le_sum hm
  rw [sum_add_distrib,← mul_sum] at hsum
  have hv := hsum.trans (add_le_add (mul_le_mul_of_nonneg_left (band_mass hw hf hl)
    (by unfold L;have := X.pos ∅ ∅;positivity)) (bundled X Y E hd))
  have hm₀ := calcM ∅ (empty_subset _) (disjoint_empty_right _) (by
    rw [modP,prod_empty]; exact one_le_pow₀ (by omega))
  rw [modP,prod_empty,Nat.cast_one,div_one] at hm₀
  have he₀ := rem_mono X Y (D:=E) (show P ⊆ D from subset_union_left) ∅
  have hlower : 1/(27*(log w)^4) ≤ localDensity P := by
    refine (Sifting.high_density P hw hp hlo hi).trans ?_
    refine prod_le_prod₀ ?_ ?_
    · intro i h
      have hh : (16:ℝ) < i := by exact_mod_cast hlo i h
      rw [sub_nonneg,div_le_iff₀ (by linarith : (0:ℝ) < i)]
      linarith
    intro i _
    apply sub_le_sub_left
    rw [← one_div]
    gcongr
    norm_num
  have hmain : X.val ∅ ∅/(270*(log w)^4) ≤ L/10 := by
    unfold L
    rw [show X.val ∅ ∅/(270*(log w)^4) = (X.val ∅ ∅*(1/(27*(log w)^4)))/10 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlower (X.pos ∅ ∅)) (by norm_num)
  unfold scorer
  change _ ≤ _ + 9*remain X Y E D ∅
  have hL' : 0 ≤ L := hL
  linarith only [hmain,hv,hm₀,he₀,hL',neg_le_abs (X.val P ∅ - L)]

end
end Barycenter.Weighted

-- WeightLoss
namespace Barycenter.Weighted
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

variable {N H : ℕ} {J : Plane N H} {X Y Z : ℝ}

lemma total_error (h : Weigh.medium P z R) (hz : 16 ≤ z) (hr : 16 ≤ R)
    (hb : Bound J X Y Z) (E k : ℕ) :
    errTotal (J.thin z.primesLE) P E ≤ loss J P E z k + price N R z k X Y Z := by
  have hp := mul_nonneg (mul_nonneg hb.x hb.y) hb.z
  have ht := tail_pos z k
  rw [errTotal,remain_empty]
  simp only [Weigh.err,productM,productModel,disjoint_empty_left,ite_true,
    show localDensity ∅=1 from prod_empty,mul_one]
  refine (sum_le_sum fun U _ => thin_comparison J z U).trans ?_
  have heq (U : SetN) :
      (∑ T∈z.primesLE.powerset,delta J U T) =
        (∑ T∈light z k,delta J U T) + ∑ T∈heavy z k,delta J U T := by
    simpa only [light,heavy,not_le] using
      (sum_filter_add_sum_filter_not z.primesLE.powerset (fun T => modP T ≤ z^k) (delta J U)).symm
  simp_rw [heq,sum_add_distrib]
  refine add_le_add_right ?_ _
  refine (sum_le_sum fun U hu => tail_sum h hu hz k hb).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (trial_harmonic h hr) (by positivity)


lemma force_d (h : Bound J X Y Z) {d : ℕ} (hd : 0 < d) :
    J.raw.val ∅ {d} ≤ 3*(N:ℝ)^3*(X*Y*Z)/(d:ℝ) := by
  have hp : 0 ≤ X*Y*Z := mul_nonneg (mul_nonneg h.x h.y) h.z
  have he (u : PairNat) (hu' : u∈pairs N) :
      ∑ i∈range N, density J.A J.B J.C (u,i) * test (validHit H (value (u,i)) ∅ {d}) ≤
        (3*(N:ℝ)/(d:ℝ))*(X*Y*Z) := by
    have ht : ((goodIndices N H (d) u).card:ℝ) ≤ 3*(N:ℝ)/(d:ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast (Nat.le_div_iff_mul_le hd).mp (indices_count (H:=H) hd u hu')
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht hp)
    rw [← nsmul_eq_mul,← sum_const,goodIndices,sum_filter]
    apply sum_le_sum
    intro i hi
    have he : (u,i)∈prism N := mem_product.mpr ⟨hu',hi⟩
    simp only [validHit,notMem_empty,false_implies,implies_true,true_and,mem_singleton,forall_eq]
    by_cases hv : H < value (u,i)
    · by_cases hn : value (u,i) ≡ H [MOD d]
      · rw [ite_eq_left (show H < i+u.1+u.2 ∧ i+u.1+u.2 ≡ H [MOD d] from ⟨hv,hn⟩)]
        rw [test,ite_eq_left hn,mul_one]
        exact h.row _ he
      rw [test,ite_eq_right hn,mul_zero]
      split <;> first | exact hp | exact le_rfl
    rw [J.early _ he (not_lt.mp hv),zero_mul]
    split <;> first | exact hp | exact le_rfl
  have hh := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,pair_card,Nat.cast_pow] at hh
  simp only [Plane.raw,measured,empty_union,prism,sum_product]
  exact hh.trans_eq (by ring)


lemma square_cost (h : Bound J X Y Z) (hw : 16 ≤ w) :
    ∑ l∈band w, J.raw.val ∅ {l*l} ≤ 3*(N:ℝ)^3*(X*Y*Z)/(w:ℝ) := by
  have hp : 0 ≤ X*Y*Z := mul_nonneg (mul_nonneg h.x h.y) h.z
  refine (sum_le_sum (fun l hl => force_d h (Nat.mul_pos (band_info hl).1.pos
    (band_info hl).1.pos))).trans ?_
  simp only [Nat.cast_mul]
  simpa only [mul_sum,← mul_div_assoc,mul_one] using
    mul_le_mul_of_nonneg_left (squares hw) (show 0 ≤ 3*(N:ℝ)^3*(X*Y*Z) by positivity)
end
end Barycenter.Weighted

-- WeightTally
namespace Barycenter.Weighted
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

lemma list_partition (xs : List ℕ) (Y : ℕ) :
    (xs.filter (fun v => decide (v ≤ Y))).length +
    (xs.filter (fun v => decide (Y < v))).length = xs.length := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    by_cases h : v ≤ Y
    · simp [h,not_lt.mpr h]; omega
    · simp [h,not_le.mp h]; omega


def marks (w u : ℕ) := (band w).filter fun p => p ∣ u

lemma tally23 (hw : 1 ≤ w) (hu : Rough w.primesLE u) (ht : u < w^39168)
    (few : (marks w u).card ≤ 7) (sqfree : ∀ l∈band w,¬l*l ∣ u) :
    u.primeFactorsList.length ≤ 23 := by
  have hu' := hu.1
  let Y := w^2304
  let xs := u.primeFactorsList
  let sm := xs.filter (fun v => decide (v ≤ Y))
  let lg := xs.filter (fun v => decide (Y < v))
  have split : sm.length+lg.length = u.primeFactorsList.length := list_partition xs Y

  have hband (l : ℕ) (hl : l∈sm) : l∈band w := by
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
  have sub : sm.toFinset ⊆ marks w u := by
    intro l h
    have hl := List.mem_toFinset.mp h
    exact mem_filter.mpr ⟨hband l hl,Nat.dvd_of_mem_primeFactorsList (List.mem_filter.mp hl).1⟩
  have hc : sm.length ≤ 7 := by
    rw [← List.toFinset_card_of_nodup nd]
    exact (card_le_card sub).trans few
  have big (ys : List ℕ) (hy : ∀ l ∈ ys, Y ≤ l) : Y^ys.length ≤ ys.prod := by
    induction ys with
    | nil => simp
    | cons l ys ih =>
      rw [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (hy l (by simp)) (ih (fun i hi => hy i (by simp [hi])))
  have hprod : Y^lg.length ≤ u := by
    refine le_trans (big _ (fun i hi => le_of_lt (of_decide_eq_true (List.mem_filter.mp hi).2))) ?_
    have h := (show lg.Sublist xs from List.filter_sublist).prod_dvd_prod
    unfold xs at h
    rw [Nat.prod_primeFactorsList (by omega)] at h
    exact Nat.le_of_dvd (by omega) h
  have hl : lg.length < 17 := by
    by_contra! hh
    have h := (Nat.pow_le_pow_right (by unfold Y; positivity : 0 < Y) hh).trans hprod
    unfold Y at h
    rw [← pow_mul] at h
    exact (not_le_of_gt ht) h
  omega






end
end Barycenter.Weighted

-- WeightAny
namespace Barycenter.Weighted
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

lemma row_any (h : Board t u F) (z : ℕ) (P U : SetN)
    {x : ℕ × ℕ} (hx : x∈F) :
    ∑ i∈range (edgeN t),
      density (aWeight t F) (bWeight t u z) (cWeight t z) (flipY t x,i) *
        test (validHit (edgeN t) (value (flipY t x,i)) P U) =
      (trueMass u t x.1 x.2 z).val P U := by
  obtain ⟨m,y⟩ := x
  have hh : Triple.box t u m y := (h _ hx).1
  have hy : y ≤ edgeN t := by unfold Triple.box at hh; unfold edgeN; omega
  have hs : Triple.segment t u ⊆ range (edgeN t) := by
    intro i hi
    have := mem_Ioc.mp hi
    rw [mem_range]
    unfold Triple.box at hh
    unfold edgeN
    omega
  have hv (i : ℕ) : validHit (edgeN t) (value (flipY t (m,y),i)) P U ↔
      validHit y (m+i) P U := by
    have he (l : ℕ) : value (flipY t (m,y),i) ≡ edgeN t [MOD l] ↔ m+i ≡ y [MOD l] := by
      change i+m+(edgeN t-y) ≡ edgeN t [MOD l] ↔ _
      rw [add_comm i m]
      constructor
      · intro h₁
        apply Nat.ModEq.add_right_cancel' (edgeN t-y)
        rwa [Nat.add_sub_of_le hy]
      intro h₁
      simpa only [Nat.add_sub_of_le hy] using h₁.add_right (edgeN t-y)
    simp only [validHit,he]
  have ha : aWeight t F m (edgeN t-y)=1 :=
    ite_eq_left (show (m,edgeN t-y)∈F.image (flipY t) from mem_image_of_mem _ hx)
  rw [← sum_subset hs]
  · simp only [trueMass,measured,empty_union]
    apply sum_congr rfl
    intro i hi
    obtain ⟨_,_,_,_,h₁,h₂,_⟩ := inside hh hi
    rw [hv]
    simp only [density,flipY,ha,bWeight,cWeight,Nat.sub_sub_self hy,hi,h₁,h₂,and_self,
      ite_true,one_mul,trueW]
    ring
  intro i _ hi
  simp [density,bWeight,hi]

lemma full_any (h : Board t u F) (z : ℕ) (P U : SetN) :
    (boardPlane h z).raw.val P U = ∑ x∈F,(trueMass u t x.1 x.2 z).val P U := by
  simp only [Plane.raw,boardPlane,measured,prism,empty_union,sum_product]
  rw [← sum_subset h.image]
  · rw [sum_image h.inj]
    exact sum_congr rfl (fun x hx => row_any h z P U hx)
  intro x _ hx
  simp [density,aWeight,hx]

lemma split_any (h : Board t u F) (z : ℕ) (P V U : SetN) :
    ((boardPlane h z).thin P).val V U = ∑ x∈F,(trueMass u t x.1 x.2 z).val (P∪V) U := by
  rw [← full_any h z (P ∪ V) U]
  simp only [Plane.thin,Plane.raw,measured,empty_union]

end
end Barycenter.Weighted

-- WeightDefect
namespace Barycenter.Weighted
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

def Pass23 (m y w : ℕ) :=
  ∃ q r : ℕ, Pair m q ∧ r < m ∧ r.Prime ∧ q ≠ r ∧ Mid m q ∧ q+r=y ∧
    Rough w.primesLE (m-r) ∧ (m-r).primeFactorsList.length ≤ 23

lemma test_pos (p : Prop) : 0 ≤ test p := by unfold test;split <;> norm_num

lemma defective {i : ℕ} (h : Triple.box t u m y) (hi : i∈Triple.segment t u)
    (hw : 16 ≤ w) (ht : 20*t < w^39168) (hn : ¬Pass23 m y w)
    (he : i≠y/2) (hf : trueW z m y i ≠ 0) (hh : validHit y (m+i) w.primesLE ∅) :
    (8:ℝ) ≤ (∑ l∈band w,test (validHit y (m+i) w.primesLE {l})) +
      8*(∑ l∈band w,test (validHit y (m+i) ∅ {l*l})) := by
  obtain ⟨_,hm,hy,hc,_,_,hr,hl⟩ := inside h hi
  have hd (p : ℕ) (hp : p ∣ m-(y-i)) : m+i ≡ y [MOD p] := by
    exact ((Nat.modEq_iff_dvd' (by omega : y ≤ m+i)).mpr
      (by rwa [show m+i-y=m-(y-i) by omega])).symm
  by_cases sq : ∃ l∈band w, l*l ∣ m-(y-i)
  · obtain ⟨l,h₁,h₂⟩ := sq
    have hs : validHit y (m+i) ∅ {l*l} := by simp [validHit,hd _ h₂]
    refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => test_pos _) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum
      (f:=fun p => test (validHit y (m+i) ∅ {p*p})) (fun _ _ => test_pos _) h₁) (by norm_num : (0:ℝ)≤8))
    rw [test,ite_eq_left hs,mul_one]
  push Not at sq
  have hfew : 8 ≤ (marks w (m-(y-i))).card := by
    by_contra! hg
    apply hn
    unfold trueW at hf
    obtain ⟨ha,h₃⟩ := mul_ne_zero_iff.mp hf
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ha
    have hrw : Rough w.primesLE (m-(y-i)) := ⟨hl,fun p hp hv => hh.1 p hp (hd p hv)⟩
    exact ⟨i,y-i,⟨hm,prime_of_weight (norm_ne_zero_iff.mp h₁),
      prime_of_weight (norm_ne_zero_iff.mp h₂)⟩,hr,prime_of_weight (norm_ne_zero_iff.mp h₃),
        by omega,hc,by omega,hrw,tally23 (by omega) hrw
          (((Nat.sub_le _ _).trans h.2.2.1).trans_lt ht) (by omega) sq⟩
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => test_pos _))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show marks w (m-(y-i)) ⊆ band w from filter_subset _ _) (fun _ _ _ => test_pos _))
  rw [sum_congr (g:=fun _ => (1:ℝ)) rfl (fun l h₁ => ?_),sum_const,nsmul_eq_mul,mul_one]
  · exact_mod_cast hfew
  have hs : validHit y (m+i) w.primesLE {l} :=
    ⟨hh.1,by simp [hd _ (mem_filter.mp h₁).2]⟩
  rw [test,ite_eq_left hs]

end
end Barycenter.Weighted

-- WeightRow
namespace Barycenter.Weighted
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

lemma row_cost (h : Triple.box t u m y) (hw : 16 ≤ w) (ht : 20*t < w^39168)
    (hn : ¬Pass23 m y w) (z : ℕ) :
    8*(trueMass u t m y z).val w.primesLE ∅ ≤
      8*scaleFactor t + (∑ l∈band w,(trueMass u t m y z).val w.primesLE {l}) +
      8*(∑ l∈band w,(trueMass u t m y z).val ∅ {l*l}) := by
  have hp := log_nonneg (by exact_mod_cast (show 1 ≤ t by have := h.1;omega) : (1:ℝ) ≤ t)
  have hn' : 0 ≤ scaleFactor t := by unfold scaleFactor;positivity
  have hd : (∑ i∈Triple.segment t u,if i=y/2 then 8*scaleFactor t else 0) ≤ 8*scaleFactor t := by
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
      ∑ l∈band w,test (validHit y (m+i) S {f l}) :=
    mul_nonneg hh' (sum_nonneg fun _ _ => test_pos _)
  have ha := ht' w.primesLE (fun l => l)
  have hb := mul_nonneg (show (0:ℝ) ≤ 8 by norm_num) (ht' ∅ (fun l => l*l))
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
      rw [zero_add,mul_comm 8,← mul_assoc 8, mul_comm 8 (trueW _ _ _ _),mul_assoc,← mul_add]
      exact mul_le_mul_of_nonneg_left (defective h hi hw ht hn he hf hh) hh'
  rw [test,ite_eq_right hh,mul_zero,mul_zero]
  exact add_nonneg (add_nonneg (by split <;> positivity) ha) hb

end
end Barycenter.Weighted

-- WeightChoice
namespace Barycenter.Weighted
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

structure Better (t a z b k R w : ℕ) : Prop extends Stages t z b k R w (K a) where
  lb : (log t)^(B a) ≤ (b:ℝ)
  ub : ((b^130:ℕ):ℝ) ≤ (log t)^(J a)
  tailb : tail b k ≤ 1/(b:ℝ)
  rt : R ≤ t
  tw : t < (w+1)^39060

  cap : 20*t < w^39168
  frm : From w
  ln : 1000 ≤ log w
  more : b^k*w^2440 ≤ R

lemma choose23 (W : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ w : ℕ, W ≤ w ∧ 6000 ≤ w ∧ w^39060 ≤ t ∧ t < (w+1)^39060 := by
  let V := max W 6000
  filter_upwards [eventually_ge_atTop (V^39060)] with t ht
  rcases select_level t 39060 (by decide) with h|⟨w,_,hw,hw'⟩
  · exact False.elim (h.not_ge ((Nat.pow_le_pow_left
      (by unfold V;omega : 8 ≤ V) 39060).trans ht))
  have hv : V ≤ w := by
    by_contra! hh
    exact hw'.not_ge ((Nat.pow_le_pow_left hh 39060).trans ht)
  exact ⟨w,(le_max_left _ _).trans hv,(le_max_right _ _).trans hv,hw,hw'⟩


lemma cap_aux {e : ℕ} (hw : 6000 ≤ w) (h : 2^e ≤ w) (ht : t < (w+1)^e) : 20*t < w^(e+2) := by
  refine (Nat.mul_lt_mul_of_pos_left ht (by decide : 0 < 20)).trans_le ?_
  have he : (w+1)^e ≤ w^(e+1) := by
    rw [pow_succ']
    exact (Nat.pow_le_pow_left (by omega : w+1 ≤ 2*w) e).trans
      (by rw [mul_pow];exact Nat.mul_le_mul_right _ h)
  rw [show e+2=e+1+1 from rfl,pow_succ']
  exact Nat.mul_le_mul (by omega) he

lemma select23 (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ z b k R w : ℕ, Better t a z b k R w := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨W,hW⟩ := eventually_atTop.mp ((level_exists (B a)).and ((hg.eventually_ge_atTop 78120).and
    (eventually_from.and (eventually_ge_atTop (2^39060)))))
  filter_upwards [first_level a,choose23 W] with t h₁ h₂
  obtain ⟨z,k',hz,hr⟩ := h₁
  obtain ⟨w,hw,hw',hs,ht⟩ := h₂
  obtain ⟨⟨b,k,hb⟩,hl,hf,hbig⟩ := hW w hw
  have h := hb w le_rfl (by omega)
  change 78120 ≤ log w at hl
  have hl' := hr.2.1
  have hlog : 1 ≤ log t := by linarith only [hl']
  have hp : 1 ≤ log w := by linarith only [hl]
  have hw₁ : w^2441 ≤ t := (Nat.pow_le_pow_right (by omega) (by decide : 2441≤39060)).trans hs
  have hw₂ : w ≤ w^2441 := Nat.le_self_pow (by decide) _
  have hw₃ : log w ≤ log t :=
    Real.log_le_log (by positivity) (by exact_mod_cast hw₂.trans hw₁)
  have hx : log t ≤ (log w)^2 := log_cross hw' ht hr.1 (by norm_num;exact hl)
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
  have hc := (cap_aux hw' hbig ht).trans_le
    (Nat.pow_le_pow_right (by omega) (by decide : 39060+2 ≤ 39168))
  have hm : b^k*w^2440 ≤ w^2441 :=
    (Nat.mul_le_mul_right _ hb₅).trans_eq (pow_succ' w 2440).symm
  have hz' := hz.1
  refine ⟨z,b,k,w^2441,w,⟨⟨hr,hb₁,(Nat.le_self_pow (by decide : (130:ℕ) ≠ 0) b).trans hb₃,hb₄,hw₂,?_,?_,?_⟩,
    ?_,hb₂,tail_unit h,hw₁,ht,hc,hf,by linarith only [hl],hm⟩⟩
  · refine (Nat.mul_le_mul_right _ hb₃).trans ?_
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by omega) (by omega : 89+1≤k'+200)).trans hz.2.2.2.2.2
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide : 130 ≤ 2440))).trans hm
  · refine (Nat.mul_le_mul_right (((w^2441)^8)^2) (Nat.mul_le_mul hw' hb₄)).trans ?_
    rw [← sq,← pow_mul,← pow_mul,← pow_add]
    exact ((Nat.pow_le_pow_right (by omega) (by decide : 2+2441*8*2 ≤ 39060)).trans hs).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0<100))
  · exact (pow_le_pow_left₀ (by linarith only [hlog]) hx (B a)).trans
      (by rw [← pow_mul];exact (pow_le_pow_right₀ hp (by omega : 2*B a ≤ 2*(B a+6))).trans h.2.2.1)

end
end Barycenter.Weighted

-- WeightStage
namespace Barycenter.Weighted
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

def sqMain (t w : ℕ) :=
   3*(edgeN t:ℝ)^3*(1*(4*log t)^2*(4*log t))/(w:ℝ)

lemma score_cost (h : Board t u F) (hu : window t u) (hs : Better t a z b k R w)
    (hf : ∀ x∈F,¬Pass23 x.1 x.2 w) :
    scorer ((boardPlane h z).thin b.primesLE) (w.primesLE \ b.primesLE) w ≤
      (F.card:ℝ)*(8*scaleFactor t) + 8*sqMain t w := by
  have hw := hs.h1.trans hs.h3
  have hh := sum_le_sum (s:=F) fun x hx => row_cost (h x hx).1 hw hs.cap (hf x hx) z
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum] at hh
  conv_rhs at hh =>
    lhs
    rhs
    rw [sum_comm]
  conv_rhs at hh =>
    rhs
    rhs
    rw [sum_comm]
  have hv := square_cost (Combine.bounded h hu.1 hu.2.2 z) hw
  simp_rw [full_any] at hv
  simp_rw [scorer,split_any,union_sdiff_of_subset (Nat.primesLE_mono hs.h3)]
  unfold sqMain
  linarith only [hh,hv]

lemma stage23 (h : Board t u F) (hu : window t u) (hs : Better t a z b k R w)
    (hf : ∀ x∈F,¬Pass23 x.1 x.2 w) :
    ∃ L : ℝ, L^8 ≤ loss8 t b R ∧
      ((boardPlane h z).thin b.primesLE).val ∅ ∅/(270*(log w)^4) ≤
        (F.card:ℝ)*(8*scaleFactor t) + 8*sqMain t w + 9*(L + priceMain t b k R) := by
  let P := w.primesLE \ b.primesLE
  have hv (i : ℕ) (hi : i∈P) : b < i ∧ i ≤ w := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    have hh := Nat.mem_primesLE.mp h₁
    exact ⟨lt_of_not_ge fun he => h₂ (Nat.mem_primesLE.mpr ⟨he,hh.2⟩),hh.1⟩

  have hw := hs.h1.trans hs.h3
  have hr := hw.trans hs.h4
  have hp : Weigh.medium P b R := ⟨fun _ h => (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2,
    fun i hi => ⟨(hv i hi).1,(hv i hi).2.trans hs.h4⟩⟩
  have hu' : w^2304 ≤ R := (Nat.pow_le_pow_right (by omega) (by decide : 2304 ≤ 2440)).trans
    ((Nat.le_mul_of_pos_left _ (pow_pos (by have := hs.h1;omega) _)).trans hs.more)
  have hq : Weigh.medium (P∪band w) b R := by
    refine ⟨fun l hl => ?_,fun l hl => ?_⟩
    · exact (mem_union.mp hl).elim (hp.1 l) fun h' => (band_info h').1
    exact (mem_union.mp hl).elim (hp.2 l) fun h' =>
      ⟨hs.h3.trans_lt (band_info h').2.1,(band_info h').2.2.trans hu'⟩
  have hb := Combine.bounded h hu.1 hu.2.2 z
  have he := short_sum hq (by have := hs.h1;omega) hr (hs.h3.trans hs.h4) hs.more hs.h7 hb
  refine ⟨_,he,?_⟩
  have hd := scorer_lower ((boardPlane h z).thin b.primesLE)
    (show P ⊆ w.primesLE from sdiff_subset) (fun i hi => hs.h1.trans_lt (hv i hi).1)
    hw hs.frm hs.ln (le_refl (w^2440))
  exact hd.trans (add_le_add (score_cost h hu hs hf)
    (mul_le_mul_of_nonneg_left (total_error hq hs.h1 hr hb _ _) (by norm_num)))

end
end Barycenter.Weighted

-- WeightSmall
namespace Barycenter.Weighted
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

lemma loss_small23 (h : Better t a z b k R w) (hl : Large t) {L : ℝ} (he : L^8 ≤ loss8 t b R) :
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

lemma price_small23 (h : Better t a z b k R w) (hl : Large t) :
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

lemma budget_small23 (h : Better t a z b k R w) (hl : Large t) :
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

lemma square_small23 (h : Better t a z b k R w) (hl : Large t) :
    sqMain t w ≤ toler t a := by
  have hv : 1 ≤ log t := by linarith [hl.h₁]
  have hc : 3*(100:ℝ)^3*64 ≤ log t := by linarith [hl.h₁]
  have hd := ((pow_le_pow_right₀ hv (by unfold B;omega : a+12+1+3 ≤ B a)).trans h.lb).trans
    (Nat.cast_le.mpr h.h3)
  refine le_trans (le_of_eq ?_) (squeeze hc (by positivity : 0 ≤ (t:ℝ)^3) hv hd)
  unfold sqMain edgeN
  rw [Nat.cast_mul,Nat.cast_ofNat]
  ring

end
end Barycenter.Weighted

-- WeightBoard
namespace Barycenter.Weighted
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

lemma economy23 {L T F V : ℝ} (hl : 10^14 ≤ L) (ht : L^12 ≤ T)
    (hf : 0 ≤ F) (hv : 0 ≤ V)
    (he : F*(T/(9600*L^4)) ≤ 270*L^4*(F*(8*(4*L)^3) + (8*V+9*(V+V)))+V) :
    F*T ≤ L^12*V := by
  have hp : 1 ≤ L := by linarith
  have hp' : 0 < L := by linarith
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at he
  have hh : 2*(270*L^4*(F*(8*(4*L)^3))*(9600*L^4)) ≤ F*T := by
    have h₀ : 2*270*8*64*9600*L^11 ≤ T := by
      refine le_trans ?_ ht
      rw [show L^12=L^11*L from pow_succ _ 11,mul_comm (L^11)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_left h₀ hf]
  have h₁ : 2*(270*L^4*(8*V+9*(V+V))+V)*(9600*L^4) ≤ L^12*V := by
    have h₂ := pow_le_pow_right₀ hp (by decide : (4:ℕ) ≤ 8)
    have h₃ := pow_le_pow_right₀ hp (by decide : (9:ℕ) ≤ 12)
    have hu := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ L^8)
    linarith [mul_le_mul_of_nonneg_right h₂ hv,mul_le_mul_of_nonneg_right h₃ hv,
      mul_le_mul_of_nonneg_right hu hv, show 0 ≤ L^8*V by positivity]
  linarith only [he,hh,h₁]

theorem board23 (h : Board t u F) (hu : window t u) (hs : Better t a z b k R w)
    (hl : Large t) (hf : ∀ x∈F,¬Pass23 x.1 x.2 w) :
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
  have h₁ := first_stage h hu hs.toStages
  obtain ⟨L,hL,h₂⟩ := stage23 h hu hs hf
  have he := h₂.trans (add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_left (square_small23 hs hl) (by norm_num : (0:ℝ) ≤ 8)) _)
    (mul_le_mul_of_nonneg_left (add_le_add (loss_small23 hs hl hL)
      (price_small23 hs hl)) (by norm_num : (0:ℝ) ≤ 9)))
  rw [div_le_iff₀ (by positivity),mul_comm _ (270*(log w)^4)] at he
  have hev : ((boardPlane h z).thin b.primesLE).val ∅ ∅ ≤
      270*(log t)^4*((F.card:ℝ)*(8*(4*log t)^3)+ (8*toler t a + 9*(toler t a+toler t a))) := by
    unfold scaleFactor at he
    rw [add_assoc] at he
    exact he.trans (by gcongr)
  have h₀ : (t:ℝ)/(9600*(log t)^4) ≤ lossMain t z := by unfold lossMain;gcongr
  have hh := (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℝ) F.card)).trans
    (h₁.trans (add_le_add hev (budget_small23 hs hl)))
  have hh' := economy23 hl.h₁ hl.h₄ (Nat.cast_nonneg _) hv hh
  unfold toler at hh'
  rw [pow_add,← mul_div_assoc,le_div_iff₀ (by positivity)] at hh'
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ)*(log t)^12 by positivity)
  linarith only [hh']

end
end Barycenter.Weighted

-- WeightParent
namespace Barycenter.Weighted
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

def Strict23 (t u : ℕ) := 1 < u ∧ u.primeFactorsList.length ≤ 23 ∧
  ∀ p : ℕ,p.Prime → p∣u → t < p^39060

def Accepted23 (t m y : ℕ) :=
  ∃ q r : ℕ, Pair m q ∧ r < m ∧ r.Prime ∧ q ≠ r ∧ Mid m q ∧ q+r=y ∧ Strict23 t (m-r)

lemma pass23_ok (ht : t < (w+1)^39060) (h : Pass23 m y w) : Accepted23 t m y := by
  obtain ⟨q,r,hq,hr,hr',hd,hc,he,hp,hs⟩ := h
  have hg (l : ℕ) (hl : Nat.Prime l) (hu : l ∣ m-r) : w+1 ≤ l :=
    lt_of_not_ge (fun hlt => hp.2 l (Nat.mem_primesLE.mpr ⟨hlt,hl⟩) hu)
  exact ⟨q,r,hq,hr,hr',hd,hc,he,hp.1,hs,
    fun p h₁ h₂ => ht.trans_le (Nat.pow_le_pow_left (hg p h₁ h₂) _)⟩

def weak23 (t u : ℕ) := (grid t).filter fun x =>
  Triple.box t u x.1 x.2 ∧ Clean x.1 x.2 ∧ ¬Accepted23 t x.1 x.2

lemma weak23_board (t u : ℕ) : Board t u (weak23 t u) := by
  intro x hx
  obtain ⟨_,hh,hg,_⟩ := mem_filter.mp hx
  exact ⟨hh,hg⟩

theorem weak23_bound (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 12*t →
      ((weak23 t u).card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  filter_upwards [select23 a,large_eventually] with t hh hl u hu hu'
  obtain ⟨z,b,k,R,w,h⟩ := hh
  refine board23 (weak23_board t u) ⟨h.h0.1,hu,hu'⟩ h hl ?_
  intro x hx he
  obtain ⟨_,hb,_,hn⟩ := mem_filter.mp hx
  exact hn (pass23_ok h.tw he)


def deficient23 (t : ℕ) := weak23 t (6*t) ∪ weak23 t (11*t)

theorem few_deficient23 (a : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((deficient23 t).card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [weak23_bound (a+1),he.eventually_ge_atTop 2] with t h hl
  change 2 ≤ log t at hl
  have hp : 0 < log t := by linarith
  have hu : ((deficient23 t).card:ℝ) ≤ (weak23 t (6*t)).card + ((weak23 t (11*t)).card:ℝ) :=
    by exact_mod_cast card_union_le _ _
  have h₁ := h (6*t) (by omega) (by omega)
  have h₂ := h (11*t) (by omega) (by omega)
  rw [pow_succ] at h₁ h₂
  apply le_of_mul_le_mul_right _ hp
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hu (show 0≤ (log t)^a*log t by positivity),
    mul_le_mul_of_nonneg_right hl (sq_nonneg (t:ℝ))]

theorem accepted_grid23 :
    ∀ᶠ t : ℕ in atTop, ∀ m y : ℕ, 16*t ≤ m → m ≤ 20*t → m ≤ 2*y+12 → 2*y ≤ 3*m+12 →
      Clean m y → (m,y)∉deficient23 t → Accepted23 t m y := by
  filter_upwards [eventually_ge_atTop 16] with t ht' m y hm hm' hy hy' hg hf
  have hi : (m,y)∈grid t := mem_product.mpr
    ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  by_contra hc
  rcases le_total y m with h|h
  · have hb : Triple.box t (6*t) m y := ⟨ht',hm,hm',hy,hy',Or.inl ⟨h,rfl⟩⟩
    exact hf (mem_union_left _ (mem_filter.mpr ⟨hi,hb,hg,hc⟩))
  have hb : Triple.box t (11*t) m y := ⟨ht',hm,hm',hy,hy',Or.inr ⟨h,rfl⟩⟩
  exact hf (mem_union_right _ (mem_filter.mpr ⟨hi,hb,hg,hc⟩))

def exceptions23 (t : ℕ) := cases14.biUnion fun a =>
  (tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficient23 t

lemma exceptions23_count {t : ℕ} (ht : 16 ≤ t) : (exceptions23 t).card ≤ 14*(deficient23 t).card := by
  have h (a : ℕ × ℕ) (_ : a∈cases14) :
      ((tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficient23 t).card ≤ (deficient23 t).card := by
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
    (tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficient23 t)).trans (sum_le_sum h)
  rw [sum_const,smul_eq_mul,show cases14.card=14 by unfold cases14; simp] at hh
  exact hh

theorem few_exceptions23 (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((exceptions23 t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [few_deficient23 (A+1),he.eventually_ge_atTop 14,
    eventually_ge_atTop 16] with t h hl ht
  change 14 ≤ log t at hl
  have hp : 0 < log t := by linarith
  have hm : ((exceptions23 t).card:ℝ) ≤ 14*(deficient23 t).card := by exact_mod_cast exceptions23_count ht
  rw [pow_succ] at h
  exact (mul_le_mul_of_nonneg_right hm (pow_nonneg hp.le A)).trans
    (by linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ ((deficient23 t).card:ℝ)*(log t)^A by positivity)])


theorem every_shift23 :
    ∀ᶠ t : ℕ in atTop, ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉exceptions23 t →
      ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
        ((2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*p+2*e+2*j-6)%3) → Accepted23 t (2*n+2*e) (4*p+2*e+2*j-6) := by
  filter_upwards [accepted_grid23,eventually_ge_atTop 16] with t h ht n p hn hn' hm hf e j he hj hg
  have hh := hm
  unfold Mid at hh
  have hx : (n,p) ∈ tested t := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨hn,hn'⟩,mem_range.mpr (by omega)⟩,hm⟩
  refine h _ _ (by omega) (by omega) (by omega) (by omega)
    ⟨by omega,by omega,hg⟩ ?_
  intro h₁
  exact hf (mem_biUnion.mpr ⟨(e,j),mem_product.mpr
    ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,mem_filter.mpr ⟨hx,h₁⟩⟩)

theorem within_two23 :
    ∀ᶠ t : ℕ in atTop, ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉exceptions23 t →
      ∀ e : ℕ, e ≤ 1 → ∃ y, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*n+2*e)%3=y%3 ∧ Accepted23 t (2*n+2*e) y := by
  filter_upwards [every_shift23,eventually_ge_atTop 16] with t h ht n p hn hn' hm hf e he
  let j := 4 - ((2*p+e+1+(2*n+2*e))%3)
  have hh := hm
  unfold Mid at hh
  have hg : (2*n+2*e)%3=(4*p+2*e+2*j-6)%3 := by unfold j; omega
  exact ⟨4*p+2*e+2*j-6,by unfold Nat.dist j; omega,hg,
    h n p hn hn' hm hf e j he (by unfold j; omega) (Or.inr hg)⟩


theorem relative23 (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((exceptions23 t).card:ℝ)*(log t)^A ≤ (actual t).card := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [few_exceptions23 (A+3),he.eventually_ge_atTop 256,actual_lower] with t h hl ht
  change 256 ≤ log t at hl
  have hp : 0 < log t := by linarith
  rw [pow_add] at h
  apply le_of_mul_le_mul_right _ (show 0 < 256*(log t)^2 by positivity)
  linarith [mul_le_mul_of_nonneg_right hl
    (show 0 ≤ ((exceptions23 t).card:ℝ)*(log t)^A*(log t)^2 by positivity)]


end
end Barycenter.Weighted
#print axioms Barycenter.Weighted.band_mass
#print axioms Barycenter.Weighted.scorer_lower
#print axioms Barycenter.Weighted.square_cost
#print axioms Barycenter.Weighted.tally23
#print axioms Barycenter.Weighted.row_cost
#print axioms Barycenter.Weighted.select23
#print axioms Barycenter.Weighted.stage23
#print axioms Barycenter.Weighted.board23
#print axioms Barycenter.Weighted.weak23_bound
#print axioms Barycenter.Weighted.few_exceptions23
#print axioms Barycenter.Weighted.every_shift23
#print axioms Barycenter.Weighted.within_two23
#print axioms Barycenter.Weighted.relative23
