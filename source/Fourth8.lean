-- Three genuine primes and a fourth with at most eight prime factors counted with multiplicity.
-- Partial result. Compile Fourth23 and FourthFaces first.
import Fourth23
import FourthFaces

-- EightLevel
namespace Barycenter.Eight
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
def rate8 (l : ℕ) := 1/(l:ℝ)
def Good8 (Y : Mass) (Z : SetN) (D : ℕ) :=
  ∀ S U : SetN, S ⊆ Z → U ⊆ Z → Disjoint S U → modP U ≤ D →
    ∀ l∈Z, l∉S → l∉U → 64 < l → Y.val S (insert l U) ≤ rate8 l*Y.val S U

variable (X Y : Mass) {Z S T U : SetN} {D C L : ℕ}
def bump8 (T : SetN) := ∏ l∈T,(1+4*rate8 l)
def gain8 (T : SetN) := ∏ l∈T,(1-rate8 l)

lemma bump_ge8 (T : SetN) : 1 ≤ bump8 T :=
  one_le_prod₀ fun _ _ => le_add_of_nonneg_right (by unfold rate8; positivity)

lemma extend8 {W : ℕ} (h : Good8 Y Z D) (ctrl : Strong X Y Z D S C L) (hc : 0 < C)
    (hsub : S ∪ T ⊆ Z) (dis : Disjoint S T) (hw : 0 < W) (hl : 1 ≤ L)
    (bound : ∀ l∈T,64 < l ∧ l ≤ W)
    (k : ℕ) (hu : U ⊆ Z) (hd : Disjoint (S ∪ T) U)
    (hn : modP U*C*(L*W)^k ≤ D) :
    (4:ℝ)^k * (Weigh.err X Y (S∪T) U - remain X Y D (S∪T) U) ≤ 2*Y.val S U*bump8 T := by
  induction T using Finset.induction_on generalizing k U with
  | empty =>
    simp only [union_empty] at *
    have he : L ≤ L*W := Nat.le_mul_of_pos_right L hw
    have hh := ctrl k U hu hd (le_trans (by gcongr) hn)
    simp only [bump8,prod_empty,mul_one]
    linarith [Y.pos S U]
  | @insert l T hl' ih =>
    have sub : S∪T ⊆ S∪insert l T := union_subset_union (Subset.refl _) (subset_insert _ _)
    have nmem : l∉S∪T := fun hm => (mem_union.mp hm).elim
      (fun hs => disjoint_left.mp dis hs (mem_insert_self _ _)) hl'
    have h₁ := mem_union_right S (mem_insert_self l T)
    have h₂ := disjoint_left.mp hd h₁
    have hd' := Disjoint.mono_left sub hd
    have h₃ := bound l (mem_insert_self _ _)
    have ih' {V : SetN} := ih (U:=V) (sub.trans hsub) (Disjoint.mono_right (subset_insert _ _) dis)
      (fun i hi => bound i (mem_insert_of_mem hi))
    have ss : S ⊆ S ∪ insert l T := subset_union_left
    cases k with
    | zero =>
      have he := ctrl 0 U hu (Disjoint.mono_left ss hd) (by simpa using hn)
      have hge := le_mul_of_one_le_right (show 0 ≤ 2*Y.val S U by linarith [Y.pos S U])
        (bump_ge8 (insert l T))
      simp only [pow_zero,one_mul,err] at he ⊢
      rw [sub_le_iff_le_add,abs_le]
      constructor
      · linarith [X.pos (S∪insert l T) U,Y.mono ss U,Y.pos S U,rem_pos X Y D (S∪insert l T) U]
      · linarith [le_abs_self (X.val S U-Y.val S U),rem_mono X Y (D:=D) ss U,
          Y.pos (S∪insert l T) U,X.mono ss U]
    | succ k =>
      have hn' : modP (insert l U)*C*(L*W)^k ≤ D := by
        have he : l ≤ L*W := h₃.2.trans (Nat.le_mul_of_pos_left _ hl)
        rw [show modP (insert l U) = l * modP U from prod_insert h₂]
        calc
          _ ≤ L*W*modP U*C*(L*W)^k := by gcongr
          _ = modP U*C*(L*W)^(k+1) := by ring
          _ ≤ D := hn
      have hd'' := disjoint_insert_right.mpr ⟨nmem,hd'⟩
      have e₁ := ih' (k+1) hu hd' hn
      have e₂ := ih' k (insert_subset (hsub h₁) hu) hd'' hn'
      have he : modP U ≤ D := (Nat.le_mul_of_pos_right _ hc).trans
        ((Nat.le_mul_of_pos_right _ (by positivity)).trans hn)
      have he' := h S U (ss.trans hsub) hu (Disjoint.mono_left ss hd) he l (hsub h₁)
        (fun hs => nmem (mem_union_left _ hs)) h₂ h₃.1
      have eh := mul_le_mul_of_nonneg_right he' (show 0 ≤ bump8 T by linarith [bump_ge8 T])
      rw [union_insert,rem_insert X Y nmem]
      have eq : bump8 (insert l T)=(1+4*rate8 l)*bump8 T := prod_insert hl'
      rw [eq]
      have ee := mul_le_mul_of_nonneg_left (err_insert X Y (U:=U) nmem)
        (show 0 ≤ (4:ℝ)^(k+1) by positivity)
      rw [pow_succ] at ee e₁ ⊢
      linarith only [ee,e₁,e₂,eh]

lemma toll8 {T : Finset ℕ} {K : ℕ}
    (tiny : ∀ l ∈ T, rate8 l ≤ 1/16)
    (weight : 15/2*(∑ l ∈ T, rate8 l) + 1 ≤ 2*(K:ℝ)) :
    2 * bump8 T ≤ 4^K * gain8 T := by
  let f := rate8
  have hf i : 0 ≤ f i := by unfold f rate8; positivity
  have hs i (hi : i ∈ T) : f i ≤ 1/16 := tiny i hi
  have hstep (i : ℕ) (hi : i ∈ T) :
      1+4*f i ≤ Real.exp (5*f i) * (1-f i) := by
    have h := hs i hi
    have h₀ := hf i
    have e := Real.add_one_le_exp (5/2*f i)
    have h₂ : (1+5/2*f i)^2 ≤ Real.exp (5*f i) := by
      rw [show 5*f i = 5/2*f i + 5/2*f i by ring,Real.exp_add, sq, add_comm 1]
      exact mul_self_le_mul_self (by linarith) e
    have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 1-f i by linarith)
    nlinarith [mul_nonneg (sq_nonneg (f i)) (show 0 ≤ 1-5*f i by linarith)]
  have hprod := prod_le_prod₀ (s:=T) (fun i _ => by have := hf i; linarith) hstep
  rw [prod_mul_distrib,← Real.exp_sum,← mul_sum] at hprod
  have hlog : 2*Real.exp (5*∑ i ∈ T,f i) ≤ (4:ℝ)^K := by
    have hw : 15/2*(∑ i ∈ T,f i)+1 ≤ 2*(K:ℝ) := weight
    have ht : 0 ≤ ∑ i ∈ T, f i := sum_nonneg (fun i _ => hf i)
    have hl : 2/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hn : (1:ℝ) ≤ 2*K := by linarith
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by norm_num)
      (Real.exp_pos _).ne',Real.log_exp,Real.log_pow,show Real.log 4 = 2*Real.log 2 by rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]; ring]
    nlinarith
  have hd : 0 ≤ ∏ i ∈ T, (1-f i) := prod_nonneg (fun i hi => by linarith [hs i hi])

  refine le_trans (mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hlog hd


variable (X Y : Mass) {Z S T U : SetN} {D C L : ℕ}

lemma mass_lower8 (h : Good8 Y Z D) (hsub : S∪T ⊆ Z) (dis : Disjoint S T)
    (hu : U ⊆ Z) (hd : Disjoint (S∪T) U) (hm : modP U ≤ D)
    (hb : ∀ l∈T,64 < l) : Y.val S U * gain8 T ≤ Y.val (S∪T) U := by
  induction T using Finset.induction_on with
  | empty => simp [gain8]
  | @insert l T hl ih =>
    have sub : S∪T ⊆ S∪insert l T := union_subset_union (Subset.refl _) (subset_insert _ _)
    have nmem : l∉S∪T := fun hm => (mem_union.mp hm).elim
      (fun hs => disjoint_left.mp dis hs (mem_insert_self _ _)) hl
    have h₁ := mem_union_right S (mem_insert_self l T)
    have h₂ := disjoint_left.mp hd h₁
    have hd' := Disjoint.mono_left sub hd
    have hh := hb l (mem_insert_self _ _)
    have h₃ := h (S∪T) U (sub.trans hsub) hu hd' hm l (hsub h₁) nmem h₂ hh
    have hh' : (64:ℝ) < l := by exact_mod_cast hh
    have hp : 0 ≤ 1-rate8 l := by
      rw [rate8,sub_nonneg,div_le_iff₀ (by linarith : (0:ℝ) < l)]
      linarith
    have h₄ := ih (sub.trans hsub) (Disjoint.mono_right (subset_insert _ _) dis) hd'
      (fun i hi => hb i (mem_insert_of_mem hi))
    rw [union_insert,Y.split _ _ _ nmem,show gain8 (insert l T)=(1-rate8 l)*gain8 T from prod_insert hl]
    linarith [mul_le_mul_of_nonneg_right h₄ hp]

lemma block8 {W K : ℕ} (h : Good8 Y Z D) (ctrl : Strong X Y Z D S C L) (hc : 0 < C)
    (hsub : S ∪ T ⊆ Z) (dis : Disjoint S T) (hw : 0 < W) (hl : 1 ≤ L)
    (bound : ∀ l∈T,64 < l ∧ l ≤ W)
    (ht : 2*bump8 T ≤ 4^K * gain8 T) :
    Strong X Y Z D (S∪T) (C*(L*W)^K) (L*W) := by
  intro k U hu hd hn
  have hn' : modP U*C*(L*W)^(k+K) ≤ D := by
    rw [pow_add]
    exact le_trans (le_of_eq (by ring)) hn
  have hm : modP U ≤ D := (Nat.le_mul_of_pos_right _ hc).trans
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans hn')
  have he := extend8 X Y h ctrl hc hsub dis hw hl bound (k+K) hu hd hn'
  have ha := mass_lower8 Y h hsub dis hu hd hm (fun l h => (bound l h).1)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<4^K by positivity)
  rw [pow_add] at he
  linarith only [he,mul_le_mul_of_nonneg_left ht (Y.pos S U),
    mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (4:ℝ)^K)]


lemma low8 {z k L : ℕ} {S : SetN} (hz : 2 ≤ z) (ok : pure S) (hi : ∀ l∈S,l ≤ z)
    (hh : ∀ l∈S,l ≤ 64) (hk : 12 ≤ k) (hlo : ∀ l∈S,16 < l) (hl : 1 ≤ L) : Strong X Y Z D S (z^k) L := by
  intro a U _ hd hn
  have hs : S ⊆ (Icc 17 64).filter Nat.Prime := fun i h =>
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo i h,hh i h⟩,ok i h⟩
  have hc : S.card ≤ k := (card_le_card hs).trans
    ((by decide : ((Icc 17 64).filter Nat.Prime).card ≤ 12).trans hk)
  have hp : modP S ≤ z^k := by
    refine (prod_le_prod₀ (fun _ _ => Nat.zero_le _) hi).trans ?_
    rw [prod_const]
    exact Nat.pow_le_pow_right (by omega) hc
  have hm : modP U*modP S ≤ D := (Nat.mul_le_mul_left _ hp).trans
    ((Nat.le_mul_of_pos_right _ (show 0 < L^a from by positivity)).trans hn)
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr (exact_rem X Y ok hd hm))).trans (Y.pos S U)

theorem all_levels8 (h : Good8 Y Z D) (z : ℕ) (S : SetN) (hz : 2 ≤ z)
    (ok : pure S) (hi : ∀ l∈S,l ≤ z) (hsub : S ⊆ Z) (hlo : ∀ l∈S,16 < l) :
    Strong X Y Z D S (z^24) (z^2) := by
  induction z using Nat.strong_induction_on generalizing S with
  | ind z ih =>
    by_cases small : z ≤ 64
    · exact low8 X Y hz ok hi (fun l h => (hi l h).trans small) (by decide) hlo (one_le_pow₀ (by omega))
    have hs : 2 ≤ z.sqrt := Nat.le_sqrt.mpr (by omega)
    have hsq : z.sqrt ^ 2 ≤ z := by rw [sq]; exact Nat.sqrt_le z
    let P := S.filter (fun l => l ≤ max 64 z.sqrt)
    let T := S \ P
    have hP : P ⊆ S := filter_subset _ _
    have hT : T ⊆ S := sdiff_subset
    have eq : P ∪ T = S := union_sdiff_of_subset hP
    have ht (l : ℕ) (hl : l ∈ T) : max 64 z.sqrt < l := by
      have hh := (mem_sdiff.mp hl)
      exact lt_of_not_ge (fun h => hh.2 (mem_filter.mpr ⟨hh.1,h⟩))
    have ih' : Strong X Y Z D P (z^12) z := by
      have htop : ∀ l ∈ P, l ≤ max 64 z.sqrt := fun l h => (mem_filter.mp h).2
      have hgood : pure P := fun l h => ok l (hP h)
      by_cases sh : z.sqrt ≤ 64
      · simp only [max_eq_left sh] at htop
        exact low8 X Y hz hgood (fun l h => hi l (hP h)) htop (by decide) (fun i h => hlo i (hP h)) (by omega)
      simp only [max_eq_right (not_le.mp sh).le] at htop
      have h := ih z.sqrt (Nat.sqrt_lt_self (by omega)) P hs hgood htop (hP.trans hsub) (fun i h => hlo i (hP h))
      exact mono X Y h (by rw [show 24=2*12 by decide,pow_mul]; gcongr) hsq
    have lo (l : ℕ) (hl : l ∈ T) : 64 < l := (le_max_left _ _).trans_lt (ht l hl)
    have bound : ∀ l ∈ T, l ≤ z := fun l h => hi l (hT h)

    have h₄ (l : ℕ) (_ : l∈T) : rate8 l ≤ 1/(l:ℝ) := le_rfl
    have tiny (l : ℕ) (hl : l∈T) : rate8 l ≤ 1/16 := by
      have h₁ : (64:ℝ) < l := by exact_mod_cast lo l hl
      refine (h₄ l hl).trans ?_
      rw [div_le_iff₀ (by linarith : 0 < (l:ℝ))]
      linarith
    have light : ∑ l ∈ T, rate8 l ≤ 13/10 := by
      have hh := Sifting.high_harmonic (by omega : 64 < z) T (fun l h => ok l (hT h))
        (fun l h => (le_max_right _ _).trans_lt (ht l h)) bound lo
      rw [← Rat.cast_le (K:=ℝ)] at hh
      push_cast at hh
      exact (sum_le_sum h₄).trans hh
    have hb := block8 X Y (K:=6) h ih' (by positivity)
      (show P∪T ⊆ Z from eq ▸ hsub)
      disjoint_sdiff (by omega : 0 < z)
      (by omega) (fun l h => ⟨lo l h,bound l h⟩) (toll8 tiny (by push_cast; linarith))
    rw [eq,← sq z,← pow_mul,← pow_add] at hb
    exact mono X Y hb (Nat.pow_le_pow_right (by omega) (by decide)) le_rfl



lemma product_good8 {W : ℝ} (hw : 0 ≤ W) (Z : SetN) (D : ℕ) :
    Good8 (productModel W hw) Z D := by
  intro S U _ _ hd _ l _ hl hu _
  have he : Disjoint S (insert l U) := disjoint_insert_right.mpr ⟨hl,hd⟩
  simp only [productModel,ite_eq_left he,ite_eq_left hd,rate8]
  rw [show modP (insert l U)=l*modP U from prod_insert hu,Nat.cast_mul]
  rw [show W*localDensity S/((l:ℝ)*modP U) =
    (1/(l:ℝ))*(W*localDensity S/modP U) by simp only [div_eq_mul_inv,mul_inv_rev]; ring]
 
end
end Barycenter.Eight

-- EightScore
namespace Barycenter.Eight
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

def band8 (w : ℕ) := (w^136).primesLE \ w.primesLE
lemma band_info8 {p : ℕ} (h : p∈band8 w) : p.Prime ∧ w < p ∧ p ≤ w^136 := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
  obtain ⟨h₃,h₄⟩ := Nat.mem_primesLE.mp h₁
  exact ⟨h₄,lt_of_not_ge (fun he => h₂ (Nat.mem_primesLE.mpr ⟨he,h₄⟩)),h₃⟩

lemma log136 : log 136 ≤ 4922/1000 := by
  have hh := Real.log_le_log (by norm_num : (0:ℝ) < 136^10)
    (by norm_num : (136:ℝ)^10 ≤ 2^71)
  rw [Real.log_pow,Real.log_pow] at hh
  push_cast at hh
  linarith [Real.log_two_lt_d9]

lemma band_mass8 (hw : 16 ≤ w) (hf : From w) (hl : 1000 ≤ log w) :
    ∑ l∈band8 w,1/(l:ℝ) ≤ 493/100 := by
  refine (medium (a:=w) (k:=136) _ (by omega) hf hl (by decide)
    (fun _ hi => (band_info8 hi).1) (fun _ hi => (band_info8 hi).2.1.le)
    (fun _ hi => (band_info8 hi).2.2)).trans ?_
  unfold c₀
  push_cast
  linarith [log136]

lemma squares8 (hw : 16 ≤ w) : ∑ l∈band8 w,1/((l:ℝ)*l) ≤ 1/(w:ℝ) := by
  let v := w/2*2
  have hv : 14 ≤ v := by unfold v; omega
  have hs := Sifting.square_sum (band8 w) hv (by unfold v;omega)
    (fun _ hi => (band_info8 hi).1) (fun i hi => by have := (band_info8 hi).2.1;unfold v;omega)
  rw [← Rat.cast_le (K:=ℝ)] at hs
  push_cast at hs
  refine hs.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
  exact_mod_cast (show w≤2*v by unfold v;omega)


def scorer8 (X : Mass) (P : SetN) (w : ℕ) := 5*X.val P ∅ - ∑ l∈band8 w,X.val P {l}


lemma scorer_lower8 (X : Mass) (hP : P ⊆ w.primesLE) (hlo : ∀ i∈P,16 < i)
    (hw : 16 ≤ w) (hf : From w) (hl : 1000 ≤ log w) (he : w^168 ≤ E) :
    X.val ∅ ∅/(1080*(log w)^4) ≤ scorer8 X P w + 6*errTotal X (P∪band8 w) E := by
  let Y := productM X
  let D := P∪band8 w
  let L := X.val ∅ ∅ * localDensity P
  have h₀ := real_density P
  have hp : pure P := fun i hi => (Nat.mem_primesLE.mp (hP hi)).2
  have hi (i : ℕ) (hi : i∈P) := (Nat.mem_primesLE.mp (hP hi)).1
  have hd : Disjoint P (band8 w) := disjoint_left.mpr fun i h h' => (band_info8 h').2.1.not_ge (hi i h)
  have hg := all_levels8 X Y (product_good8 (X.pos ∅ ∅) D E) w P (by omega) hp hi (show P ⊆ D from subset_union_left) hlo
  have calcM (U : SetN) (hu : U ⊆ D) (hdis : Disjoint P U) (hm : modP U ≤ w^136) :
      256*(|X.val P U-L/(modP U:ℝ)|-remain X Y E P U) ≤ L/(modP U:ℝ) := by
    have hs : modP U*w^24*(w^2)^4 ≤ E := by
      rw [← pow_mul,mul_assoc,← pow_add]
      exact (Nat.mul_le_mul_right _ hm).trans (by rw [← pow_add];exact he)
    have h := hg 4 U hu hdis hs
    simpa only [Weigh.err,Y,productM,productModel,ite_eq_left hdis,L,show (4:ℝ)^4=256 by norm_num] using h
  have hL := mul_nonneg (X.pos ∅ ∅) h₀
  have hm (l : ℕ) (h : l∈band8 w) :
      X.val P {l} ≤ 257/256*L*(1/(l:ℝ))+remain X Y E P {l} := by
    have hh := calcM {l} (singleton_subset_iff.mpr (mem_union_right _ h))
      (Disjoint.mono_right (singleton_subset_iff.mpr h) hd) (by simpa [modP] using (band_info8 h).2.2)
    simp only [modP,prod_singleton] at hh
    rw [show 257/256*L*(1/(l:ℝ))=257/256*(L/l) by ring]
    linarith [le_abs_self (X.val P {l}-L/l)]
  have hsum := sum_le_sum hm
  rw [sum_add_distrib,← mul_sum] at hsum
  have hv := hsum.trans (add_le_add (mul_le_mul_of_nonneg_left (band_mass8 hw hf hl)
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
  have hmain : X.val ∅ ∅/(1080*(log w)^4) ≤ L/40 := by
    unfold L
    rw [show X.val ∅ ∅/(1080*(log w)^4) = (X.val ∅ ∅*(1/(27*(log w)^4)))/40 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlower (X.pos ∅ ∅)) (by norm_num)
  unfold scorer8
  change _ ≤ _ + 6*remain X Y E D ∅
  have hL' : 0 ≤ L := hL
  linarith only [hmain,hv,hm₀,he₀,hL',neg_le_abs (X.val P ∅ - L)]

end
end Barycenter.Eight

-- EightRow
namespace Barycenter.Eight
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

variable {N H : ℕ} {J : Plane N H} {X Y Z : ℝ}
lemma square_cost8 (h : Bound J X Y Z) (hw : 16 ≤ w) :
    ∑ l∈band8 w, J.raw.val ∅ {l*l} ≤ 3*(N:ℝ)^3*(X*Y*Z)/(w:ℝ) := by
  have hp : 0 ≤ X*Y*Z := mul_nonneg (mul_nonneg h.x h.y) h.z
  refine (sum_le_sum (fun l hl => force_d h (Nat.mul_pos (band_info8 hl).1.pos
    (band_info8 hl).1.pos))).trans ?_
  simp only [Nat.cast_mul]
  simpa only [mul_sum,← mul_div_assoc,mul_one] using
    mul_le_mul_of_nonneg_left (squares8 hw) (show 0 ≤ 3*(N:ℝ)^3*(X*Y*Z) by positivity)

def marks8 (w u : ℕ) := (band8 w).filter fun p => p ∣ u

lemma tally8 (hw : 1 ≤ w) (hu : Rough w.primesLE u) (ht : u < w^680)
    (few : (marks8 w u).card ≤ 4) (sqfree : ∀ l∈band8 w,¬l*l ∣ u) :
    u.primeFactorsList.length ≤ 8 := by
  have hu' := hu.1
  let Y := w^136
  let xs := u.primeFactorsList
  let sm := xs.filter (fun v => decide (v ≤ Y))
  let lg := xs.filter (fun v => decide (Y < v))
  have split : sm.length+lg.length = u.primeFactorsList.length := list_partition xs Y

  have hband (l : ℕ) (hl : l∈sm) : l∈band8 w := by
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
  have sub : sm.toFinset ⊆ marks8 w u := by
    intro l h
    have hl := List.mem_toFinset.mp h
    exact mem_filter.mpr ⟨hband l hl,Nat.dvd_of_mem_primeFactorsList (List.mem_filter.mp hl).1⟩
  have hc : sm.length ≤ 4 := by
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
  have hl : lg.length < 5 := by
    by_contra! hh
    have h := (Nat.pow_le_pow_right (by unfold Y; positivity : 0 < Y) hh).trans hprod
    unfold Y at h
    rw [← pow_mul] at h
    exact (not_le_of_gt ht) h
  omega







def Pass8 (m y w : ℕ) :=
  ∃ q r : ℕ, Pair m q ∧ r < m ∧ r.Prime ∧ q ≠ r ∧ Mid m q ∧ q+r=y ∧
    Rough w.primesLE (m-r) ∧ (m-r).primeFactorsList.length ≤ 8

lemma defective8 {i : ℕ} (h : Triple.box t u m y) (hi : i∈Triple.segment t u)
    (hw : 16 ≤ w) (ht : 20*t < w^680) (hn : ¬Pass8 m y w)
    (he : i≠y/2) (hf : trueW z m y i ≠ 0) (hh : validHit y (m+i) w.primesLE ∅) :
    (5:ℝ) ≤ (∑ l∈band8 w,test (validHit y (m+i) w.primesLE {l})) +
      5*(∑ l∈band8 w,test (validHit y (m+i) ∅ {l*l})) := by
  obtain ⟨_,hm,hy,hc,_,_,hr,hl⟩ := inside h hi
  have hd (p : ℕ) (hp : p ∣ m-(y-i)) : m+i ≡ y [MOD p] := by
    exact ((Nat.modEq_iff_dvd' (by omega : y ≤ m+i)).mpr
      (by rwa [show m+i-y=m-(y-i) by omega])).symm
  by_cases sq : ∃ l∈band8 w, l*l ∣ m-(y-i)
  · obtain ⟨l,h₁,h₂⟩ := sq
    have hs : validHit y (m+i) ∅ {l*l} := by simp [validHit,hd _ h₂]
    refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => test_pos _) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum
      (f:=fun p => test (validHit y (m+i) ∅ {p*p})) (fun _ _ => test_pos _) h₁) (by norm_num : (0:ℝ)≤5))
    rw [test,ite_eq_left hs,mul_one]
  push Not at sq
  have hfew : 5 ≤ (marks8 w (m-(y-i))).card := by
    by_contra! hg
    apply hn
    unfold trueW at hf
    obtain ⟨ha,h₃⟩ := mul_ne_zero_iff.mp hf
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ha
    have hrw : Rough w.primesLE (m-(y-i)) := ⟨hl,fun p hp hv => hh.1 p hp (hd p hv)⟩
    exact ⟨i,y-i,⟨hm,prime_of_weight (norm_ne_zero_iff.mp h₁),
      prime_of_weight (norm_ne_zero_iff.mp h₂)⟩,hr,prime_of_weight (norm_ne_zero_iff.mp h₃),
        by omega,hc,by omega,hrw,tally8 (by omega) hrw
          (((Nat.sub_le _ _).trans h.2.2.1).trans_lt ht) (by omega) sq⟩
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => test_pos _))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show marks8 w (m-(y-i)) ⊆ band8 w from filter_subset _ _) (fun _ _ _ => test_pos _))
  rw [sum_congr (g:=fun _ => (1:ℝ)) rfl (fun l h₁ => ?_),sum_const,nsmul_eq_mul,mul_one]
  · exact_mod_cast hfew
  have hs : validHit y (m+i) w.primesLE {l} :=
    ⟨hh.1,by simp [hd _ (mem_filter.mp h₁).2]⟩
  rw [test,ite_eq_left hs]


lemma row_cost8 (h : Triple.box t u m y) (hw : 16 ≤ w) (ht : 20*t < w^680)
    (hn : ¬Pass8 m y w) (z : ℕ) :
    5*(trueMass u t m y z).val w.primesLE ∅ ≤
      5*scaleFactor t + (∑ l∈band8 w,(trueMass u t m y z).val w.primesLE {l}) +
      5*(∑ l∈band8 w,(trueMass u t m y z).val ∅ {l*l}) := by
  have hp := log_nonneg (by exact_mod_cast (show 1 ≤ t by have := h.1;omega) : (1:ℝ) ≤ t)
  have hn' : 0 ≤ scaleFactor t := by unfold scaleFactor;positivity
  have hd : (∑ i∈Triple.segment t u,if i=y/2 then 5*scaleFactor t else 0) ≤ 5*scaleFactor t := by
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
      ∑ l∈band8 w,test (validHit y (m+i) S {f l}) :=
    mul_nonneg hh' (sum_nonneg fun _ _ => test_pos _)
  have ha := ht' w.primesLE (fun l => l)
  have hb := mul_nonneg (show (0:ℝ) ≤ 5 by norm_num) (ht' ∅ (fun l => l*l))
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
      rw [zero_add,mul_comm 5,← mul_assoc 5, mul_comm 5 (trueW _ _ _ _),mul_assoc,← mul_add]
      exact mul_le_mul_of_nonneg_left (defective8 h hi hw ht hn he hf hh) hh'
  rw [test,ite_eq_right hh,mul_zero,mul_zero]
  exact add_nonneg (add_nonneg (by split <;> positivity) ha) hb

end
end Barycenter.Eight

-- EightChoice
namespace Barycenter.Eight
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a A : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

structure Stages8 (t z b k R w A : ℕ) : Prop where
  h0 : ready t A z
  h1 : 16 ≤ b
  h2 : b ≤ z
  h3 : b ≤ w
  h4 : w ≤ R
  h5 : b^130*z^89 ≤ t
  h6 : b^k*w^130 ≤ R
  h7 : 6000*b*R^4 ≤ edgeN t

lemma first_stage8 (h : Board t u F) (hw : window t u) (hs : Stages8 t z b k R w A) :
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

structure Better8 (t a z b k R w : ℕ) : Prop extends Stages8 t z b k R w (K a) where
  lb : (log t)^(B a) ≤ (b:ℝ)
  ub : ((b^130:ℕ):ℝ) ≤ (log t)^(J a)
  tailb : tail b k ≤ 1/(b:ℝ)
  rt : R ≤ t
  tw : t < (w+1)^678

  cap : 20*t < w^680
  frm : From w
  ln : 1000 ≤ log w
  more : b^k*w^168 ≤ R

lemma choose8 (W : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ w : ℕ, W ≤ w ∧ 6000 ≤ w ∧ w^678 ≤ t ∧ t < (w+1)^678 := by
  let V := max W 6000
  filter_upwards [eventually_ge_atTop (V^678)] with t ht
  rcases select_level t 678 (by decide) with h|⟨w,_,hw,hw'⟩
  · exact False.elim (h.not_ge ((Nat.pow_le_pow_left
      (by unfold V;omega : 8 ≤ V) 678).trans ht))
  have hv : V ≤ w := by
    by_contra! hh
    exact hw'.not_ge ((Nat.pow_le_pow_left hh 678).trans ht)
  exact ⟨w,(le_max_left _ _).trans hv,(le_max_right _ _).trans hv,hw,hw'⟩


lemma cap_aux8 {e : ℕ} (hw : 6000 ≤ w) (h : 2^e ≤ w) (ht : t < (w+1)^e) : 20*t < w^(e+2) := by
  refine (Nat.mul_lt_mul_of_pos_left ht (by decide : 0 < 20)).trans_le ?_
  have he : (w+1)^e ≤ w^(e+1) := by
    rw [pow_succ']
    exact (Nat.pow_le_pow_left (by omega : w+1 ≤ 2*w) e).trans
      (by rw [mul_pow];exact Nat.mul_le_mul_right _ h)
  rw [show e+2=e+1+1 from rfl,pow_succ']
  exact Nat.mul_le_mul (by omega) he

lemma select8 (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ z b k R w : ℕ, Better8 t a z b k R w := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨W,hW⟩ := eventually_atTop.mp ((level_exists (B a)).and ((hg.eventually_ge_atTop 1356).and
    (eventually_from.and (eventually_ge_atTop (2^678)))))
  filter_upwards [first_level a,choose8 W] with t h₁ h₂
  obtain ⟨z,k',hz,hr⟩ := h₁
  obtain ⟨w,hw,hw',hs,ht⟩ := h₂
  obtain ⟨⟨b,k,hb⟩,hl,hf,hbig⟩ := hW w hw
  have h := hb w le_rfl (by omega)
  change 1356 ≤ log w at hl
  have hl' := hr.2.1
  have hlog : 1 ≤ log t := by linarith only [hl']
  have hp : 1 ≤ log w := by linarith only [hl]
  have hw₁ : w^169 ≤ t := (Nat.pow_le_pow_right (by omega) (by decide : 169≤678)).trans hs
  have hw₂ : w ≤ w^169 := Nat.le_self_pow (by decide) _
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
  have hc := (cap_aux8 hw' hbig ht).trans_le
    (Nat.pow_le_pow_right (by omega) (by decide : 678+2 ≤ 680))
  have hm : b^k*w^168 ≤ w^169 :=
    (Nat.mul_le_mul_right _ hb₅).trans_eq (pow_succ' w 168).symm
  have hz' := hz.1
  refine ⟨z,b,k,w^169,w,⟨⟨hr,hb₁,(Nat.le_self_pow (by decide : (130:ℕ) ≠ 0) b).trans hb₃,hb₄,hw₂,?_,?_,?_⟩,
    ?_,hb₂,tail_unit h,hw₁,ht,hc,hf,by linarith only [hl],hm⟩⟩
  · refine (Nat.mul_le_mul_right _ hb₃).trans ?_
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by omega) (by omega : 89+1≤k'+200)).trans hz.2.2.2.2.2
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide : 130 ≤ 168))).trans hm
  · refine (Nat.mul_le_mul_right ((w^169)^4) (Nat.mul_le_mul hw' hb₄)).trans ?_
    rw [← sq,← pow_mul,← pow_add]
    exact ((Nat.pow_le_pow_right (by omega) (by decide : 2+169*4 ≤ 678)).trans hs).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0<100))
  · exact (pow_le_pow_left₀ (by linarith only [hlog]) hx (B a)).trans
      (by rw [← pow_mul];exact (pow_le_pow_right₀ hp (by omega : 2*B a ≤ 2*(B a+6))).trans h.2.2.1)

end
end Barycenter.Eight

-- EightStage
namespace Barycenter.Eight
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

def sqMain8 (t w : ℕ) :=
   3*(edgeN t:ℝ)^3*(1*(4*log t)^2*(4*log t))/(w:ℝ)

lemma score_cost8 (h : Board t u F) (hu : window t u) (hs : Better8 t a z b k R w)
    (hf : ∀ x∈F,¬Pass8 x.1 x.2 w) :
    scorer8 ((boardPlane h z).thin b.primesLE) (w.primesLE \ b.primesLE) w ≤
      (F.card:ℝ)*(5*scaleFactor t) + 5*sqMain8 t w := by
  have hw := hs.h1.trans hs.h3
  have hh := sum_le_sum (s:=F) fun x hx => row_cost8 (h x hx).1 hw hs.cap (hf x hx) z
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum] at hh
  conv_rhs at hh =>
    lhs
    rhs
    rw [sum_comm]
  conv_rhs at hh =>
    rhs
    rhs
    rw [sum_comm]
  have hv := square_cost8 (Combine.bounded h hu.1 hu.2.2 z) hw
  simp_rw [full_any] at hv
  simp_rw [scorer8,split_any,union_sdiff_of_subset (Nat.primesLE_mono hs.h3)]
  unfold sqMain8
  linarith only [hh,hv]

lemma stage8 (h : Board t u F) (hu : window t u) (hs : Better8 t a z b k R w)
    (hf : ∀ x∈F,¬Pass8 x.1 x.2 w) :
    ∃ L : ℝ, L^8 ≤ loss8 t b R ∧
      ((boardPlane h z).thin b.primesLE).val ∅ ∅/(1080*(log w)^4) ≤
        (F.card:ℝ)*(5*scaleFactor t) + 5*sqMain8 t w + 6*(L + priceMain t b k R) := by
  let P := w.primesLE \ b.primesLE
  have hv (i : ℕ) (hi : i∈P) : b < i ∧ i ≤ w := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    have hh := Nat.mem_primesLE.mp h₁
    exact ⟨lt_of_not_ge fun he => h₂ (Nat.mem_primesLE.mpr ⟨he,hh.2⟩),hh.1⟩

  have hw := hs.h1.trans hs.h3
  have hr := hw.trans hs.h4
  have hp : Weigh.medium P b R := ⟨fun _ h => (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2,
    fun i hi => ⟨(hv i hi).1,(hv i hi).2.trans hs.h4⟩⟩
  have hu' : w^136 ≤ R := (Nat.pow_le_pow_right (by omega) (by decide : 136 ≤ 168)).trans
    ((Nat.le_mul_of_pos_left _ (pow_pos (by have := hs.h1;omega) _)).trans hs.more)
  have hq : Weigh.medium (P∪band8 w) b R := by
    refine ⟨fun l hl => ?_,fun l hl => ?_⟩
    · exact (mem_union.mp hl).elim (hp.1 l) fun h' => (band_info8 h').1
    exact (mem_union.mp hl).elim (hp.2 l) fun h' =>
      ⟨hs.h3.trans_lt (band_info8 h').2.1,(band_info8 h').2.2.trans hu'⟩
  have hb := Combine.bounded h hu.1 hu.2.2 z
  have he := Faces.short_faces hq (by have := hs.h1;omega) hr (hs.h3.trans hs.h4) hs.more hs.h7 hb
  refine ⟨_,he,?_⟩
  have hd := scorer_lower8 ((boardPlane h z).thin b.primesLE)
    (show P ⊆ w.primesLE from sdiff_subset) (fun i hi => hs.h1.trans_lt (hv i hi).1)
    hw hs.frm hs.ln (le_refl (w^168))
  exact hd.trans (add_le_add (score_cost8 h hu hs hf)
    (mul_le_mul_of_nonneg_left (total_error hq hs.h1 hr hb _ _) (by norm_num)))

end
end Barycenter.Eight

-- EightSmall
namespace Barycenter.Eight
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

lemma loss_small8 (h : Better8 t a z b k R w) (hl : Large t) {L : ℝ} (he : L^8 ≤ loss8 t b R) :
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

lemma price_small8 (h : Better8 t a z b k R w) (hl : Large t) :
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

lemma budget_small8 (h : Better8 t a z b k R w) (hl : Large t) :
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

lemma square_small8 (h : Better8 t a z b k R w) (hl : Large t) :
    sqMain8 t w ≤ toler t a := by
  have hv : 1 ≤ log t := by linarith [hl.h₁]
  have hc : 3*(100:ℝ)^3*64 ≤ log t := by linarith [hl.h₁]
  have hd := ((pow_le_pow_right₀ hv (by unfold B;omega : a+12+1+3 ≤ B a)).trans h.lb).trans
    (Nat.cast_le.mpr h.h3)
  refine le_trans (le_of_eq ?_) (squeeze hc (by positivity : 0 ≤ (t:ℝ)^3) hv hd)
  unfold sqMain8 edgeN
  rw [Nat.cast_mul,Nat.cast_ofNat]
  ring

end
end Barycenter.Eight

-- EightBoard
namespace Barycenter.Eight
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

lemma economy8 {L T F V : ℝ} (hl : 10^14 ≤ L) (ht : L^12 ≤ T)
    (hf : 0 ≤ F) (hv : 0 ≤ V)
    (he : F*(T/(9600*L^4)) ≤ 1080*L^4*(F*(5*(4*L)^3) + (5*V+6*(V+V)))+V) :
    F*T ≤ L^12*V := by
  have hp : 1 ≤ L := by linarith
  have hp' : 0 < L := by linarith
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at he
  have hh : 2*(1080*L^4*(F*(5*(4*L)^3))*(9600*L^4)) ≤ F*T := by
    have h₀ : 2*1080*5*64*9600*L^11 ≤ T := by
      refine le_trans ?_ ht
      rw [show L^12=L^11*L from pow_succ _ 11,mul_comm (L^11)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_left h₀ hf]
  have h₁ : 2*(1080*L^4*(5*V+6*(V+V))+V)*(9600*L^4) ≤ L^12*V := by
    have h₂ := pow_le_pow_right₀ hp (by decide : (4:ℕ) ≤ 8)
    have h₃ := pow_le_pow_right₀ hp (by decide : (9:ℕ) ≤ 12)
    have hu := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ L^8)
    linarith [mul_le_mul_of_nonneg_right h₂ hv,mul_le_mul_of_nonneg_right h₃ hv,
      mul_le_mul_of_nonneg_right hu hv, show 0 ≤ L^8*V by positivity]
  linarith only [he,hh,h₁]

theorem board8 (h : Board t u F) (hu : window t u) (hs : Better8 t a z b k R w)
    (hl : Large t) (hf : ∀ x∈F,¬Pass8 x.1 x.2 w) :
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
  have h₁ := first_stage8 h hu hs.toStages8
  obtain ⟨L,hL,h₂⟩ := stage8 h hu hs hf
  have he := h₂.trans (add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_left (square_small8 hs hl) (by norm_num : (0:ℝ) ≤ 5)) _)
    (mul_le_mul_of_nonneg_left (add_le_add (loss_small8 hs hl hL)
      (price_small8 hs hl)) (by norm_num : (0:ℝ) ≤ 6)))
  rw [div_le_iff₀ (by positivity),mul_comm _ (1080*(log w)^4)] at he
  have hev : ((boardPlane h z).thin b.primesLE).val ∅ ∅ ≤
      1080*(log t)^4*((F.card:ℝ)*(5*(4*log t)^3)+ (5*toler t a + 6*(toler t a+toler t a))) := by
    unfold scaleFactor at he
    rw [add_assoc] at he
    exact he.trans (by gcongr)
  have h₀ : (t:ℝ)/(9600*(log t)^4) ≤ lossMain t z := by unfold lossMain;gcongr
  have hh := (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℝ) F.card)).trans
    (h₁.trans (add_le_add hev (budget_small8 hs hl)))
  have hh' := economy8 hl.h₁ hl.h₄ (Nat.cast_nonneg _) hv hh
  unfold toler at hh'
  rw [pow_add,← mul_div_assoc,le_div_iff₀ (by positivity)] at hh'
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ)*(log t)^12 by positivity)
  linarith only [hh']

end
end Barycenter.Eight

-- EightParent
namespace Barycenter.Eight
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube Combine Weighted
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000
variable {t u z m y w b k R E a : ℕ} {P T : SetN} {F : Finset (ℕ × ℕ)}

def Strict8 (t u : ℕ) := 1 < u ∧ u.primeFactorsList.length ≤ 8 ∧
  ∀ p : ℕ,p.Prime → p∣u → t < p^678

def Accepted8 (t m y : ℕ) :=
  ∃ q r : ℕ, Pair m q ∧ r < m ∧ r.Prime ∧ q ≠ r ∧ Mid m q ∧ q+r=y ∧ Strict8 t (m-r)

lemma pass8_ok (ht : t < (w+1)^678) (h : Pass8 m y w) : Accepted8 t m y := by
  obtain ⟨q,r,hq,hr,hr',hd,hc,he,hp,hs⟩ := h
  have hg (l : ℕ) (hl : Nat.Prime l) (hu : l ∣ m-r) : w+1 ≤ l :=
    lt_of_not_ge (fun hlt => hp.2 l (Nat.mem_primesLE.mpr ⟨hlt,hl⟩) hu)
  exact ⟨q,r,hq,hr,hr',hd,hc,he,hp.1,hs,
    fun p h₁ h₂ => ht.trans_le (Nat.pow_le_pow_left (hg p h₁ h₂) _)⟩

def weak8 (t u : ℕ) := (grid t).filter fun x =>
  Triple.box t u x.1 x.2 ∧ Clean x.1 x.2 ∧ ¬Accepted8 t x.1 x.2

lemma weak8_board (t u : ℕ) : Board t u (weak8 t u) := by
  intro x hx
  obtain ⟨_,hh,hg,_⟩ := mem_filter.mp hx
  exact ⟨hh,hg⟩

theorem weak8_bound (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 12*t →
      ((weak8 t u).card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  filter_upwards [select8 a,large_eventually] with t hh hl u hu hu'
  obtain ⟨z,b,k,R,w,h⟩ := hh
  refine board8 (weak8_board t u) ⟨h.h0.1,hu,hu'⟩ h hl ?_
  intro x hx he
  obtain ⟨_,hb,_,hn⟩ := mem_filter.mp hx
  exact hn (pass8_ok h.tw he)


def deficient8 (t : ℕ) := weak8 t (6*t) ∪ weak8 t (11*t)

theorem few_deficient8 (a : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((deficient8 t).card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [weak8_bound (a+1),he.eventually_ge_atTop 2] with t h hl
  change 2 ≤ log t at hl
  have hp : 0 < log t := by linarith
  have hu : ((deficient8 t).card:ℝ) ≤ (weak8 t (6*t)).card + ((weak8 t (11*t)).card:ℝ) :=
    by exact_mod_cast card_union_le _ _
  have h₁ := h (6*t) (by omega) (by omega)
  have h₂ := h (11*t) (by omega) (by omega)
  rw [pow_succ] at h₁ h₂
  apply le_of_mul_le_mul_right _ hp
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hu (show 0≤ (log t)^a*log t by positivity),
    mul_le_mul_of_nonneg_right hl (sq_nonneg (t:ℝ))]

theorem accepted_grid8 :
    ∀ᶠ t : ℕ in atTop, ∀ m y : ℕ, 16*t ≤ m → m ≤ 20*t → m ≤ 2*y+12 → 2*y ≤ 3*m+12 →
      Clean m y → (m,y)∉deficient8 t → Accepted8 t m y := by
  filter_upwards [eventually_ge_atTop 16] with t ht' m y hm hm' hy hy' hg hf
  have hi : (m,y)∈grid t := mem_product.mpr
    ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  by_contra hc
  rcases le_total y m with h|h
  · have hb : Triple.box t (6*t) m y := ⟨ht',hm,hm',hy,hy',Or.inl ⟨h,rfl⟩⟩
    exact hf (mem_union_left _ (mem_filter.mpr ⟨hi,hb,hg,hc⟩))
  have hb : Triple.box t (11*t) m y := ⟨ht',hm,hm',hy,hy',Or.inr ⟨h,rfl⟩⟩
  exact hf (mem_union_right _ (mem_filter.mpr ⟨hi,hb,hg,hc⟩))

def exceptions8 (t : ℕ) := cases14.biUnion fun a =>
  (tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficient8 t

lemma exceptions8_count {t : ℕ} (ht : 16 ≤ t) : (exceptions8 t).card ≤ 14*(deficient8 t).card := by
  have h (a : ℕ × ℕ) (_ : a∈cases14) :
      ((tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficient8 t).card ≤ (deficient8 t).card := by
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
    (tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficient8 t)).trans (sum_le_sum h)
  rw [sum_const,smul_eq_mul,show cases14.card=14 by unfold cases14; simp] at hh
  exact hh

theorem few_exceptions8 (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((exceptions8 t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [few_deficient8 (A+1),he.eventually_ge_atTop 14,
    eventually_ge_atTop 16] with t h hl ht
  change 14 ≤ log t at hl
  have hp : 0 < log t := by linarith
  have hm : ((exceptions8 t).card:ℝ) ≤ 14*(deficient8 t).card := by exact_mod_cast exceptions8_count ht
  rw [pow_succ] at h
  exact (mul_le_mul_of_nonneg_right hm (pow_nonneg hp.le A)).trans
    (by linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ ((deficient8 t).card:ℝ)*(log t)^A by positivity)])


theorem every_shift8 :
    ∀ᶠ t : ℕ in atTop, ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉exceptions8 t →
      ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
        ((2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*p+2*e+2*j-6)%3) → Accepted8 t (2*n+2*e) (4*p+2*e+2*j-6) := by
  filter_upwards [accepted_grid8,eventually_ge_atTop 16] with t h ht n p hn hn' hm hf e j he hj hg
  have hh := hm
  unfold Mid at hh
  have hx : (n,p) ∈ tested t := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨hn,hn'⟩,mem_range.mpr (by omega)⟩,hm⟩
  refine h _ _ (by omega) (by omega) (by omega) (by omega)
    ⟨by omega,by omega,hg⟩ ?_
  intro h₁
  exact hf (mem_biUnion.mpr ⟨(e,j),mem_product.mpr
    ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,mem_filter.mpr ⟨hx,h₁⟩⟩)

theorem within_two8 :
    ∀ᶠ t : ℕ in atTop, ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉exceptions8 t →
      ∀ e : ℕ, e ≤ 1 → ∃ y, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*n+2*e)%3=y%3 ∧ Accepted8 t (2*n+2*e) y := by
  filter_upwards [every_shift8,eventually_ge_atTop 16] with t h ht n p hn hn' hm hf e he
  let j := 4 - ((2*p+e+1+(2*n+2*e))%3)
  have hh := hm
  unfold Mid at hh
  have hg : (2*n+2*e)%3=(4*p+2*e+2*j-6)%3 := by unfold j; omega
  exact ⟨4*p+2*e+2*j-6,by unfold Nat.dist j; omega,hg,
    h n p hn hn' hm hf e j he (by unfold j; omega) (Or.inr hg)⟩


theorem relative8 (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((exceptions8 t).card:ℝ)*(log t)^A ≤ (actual t).card := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [few_exceptions8 (A+3),he.eventually_ge_atTop 256,actual_lower] with t h hl ht
  change 256 ≤ log t at hl
  have hp : 0 < log t := by linarith
  rw [pow_add] at h
  apply le_of_mul_le_mul_right _ (show 0 < 256*(log t)^2 by positivity)
  linarith [mul_le_mul_of_nonneg_right hl
    (show 0 ≤ ((exceptions8 t).card:ℝ)*(log t)^A*(log t)^2 by positivity)]


end
end Barycenter.Eight
#print axioms Barycenter.Eight.all_levels8
#print axioms Barycenter.Eight.band_mass8
#print axioms Barycenter.Eight.scorer_lower8
#print axioms Barycenter.Eight.tally8
#print axioms Barycenter.Eight.row_cost8
#print axioms Barycenter.Eight.select8
#print axioms Barycenter.Eight.stage8
#print axioms Barycenter.Eight.board8
#print axioms Barycenter.Eight.weak8_bound
#print axioms Barycenter.Eight.few_exceptions8
#print axioms Barycenter.Eight.every_shift8
#print axioms Barycenter.Eight.within_two8
#print axioms Barycenter.Eight.relative8
