-- A sieve comparison for positive weights and a fourth-form application.
-- Partial result. Compile FourthCube first.
import FourthCube

-- WeighMass
namespace Barycenter.Weigh
open Finset Real Filter Triple
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

abbrev SetN := Finset ℕ
structure Mass where
  val : SetN → SetN → ℝ
  pos : ∀ S U, 0 ≤ val S U
  split : ∀ S U l, l ∉ S → val (insert l S) U = val S U - val S (insert l U)

def rate (l : ℕ) := 4/(l:ℝ)
def Good (Y : Mass) (Z : SetN) (D : ℕ) :=
  ∀ S U : SetN, S ⊆ Z → U ⊆ Z → Disjoint S U → modP U ≤ D →
    ∀ l∈Z, l∉S → l∉U → 64 < l → Y.val S (insert l U) ≤ rate l*Y.val S U

def err (X Y : Mass) (S U : SetN) := |X.val S U - Y.val S U|
def cost (X Y : Mass) (D : ℕ) (U : SetN) :=
  if modP U ≤ D then err X Y ∅ U else 0
def remain (X Y : Mass) (D : ℕ) (S U : SetN) :=
  ∑ T∈S.powerset,cost X Y D (U ∪ T)

def Strong (X Y : Mass) (Z : SetN) (D : ℕ) (S : SetN) (C L : ℕ) :=
  ∀ k : ℕ, ∀ U : SetN, U ⊆ Z → Disjoint S U → modP U*C*L^k ≤ D →
    (4:ℝ)^k * (err X Y S U - remain X Y D S U) ≤ Y.val S U

variable (X Y : Mass) {Z S T U : SetN} {D C L : ℕ}

lemma Mass.mono (h : S ⊆ T) (U : SetN) : X.val T U ≤ X.val S U := by
  have he : T = S ∪ (T \ S) := (union_sdiff_of_subset h).symm
  rw [he]
  generalize T \ S = A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert l A _ ih =>
    rw [union_insert]
    by_cases hl : l∈S∪A
    · rwa [insert_eq_of_mem hl]
    rw [X.split _ _ _ hl]
    exact (sub_le_self _ (X.pos _ _)).trans ih

lemma rem_pos (D : ℕ) (S U : SetN) : 0 ≤ remain X Y D S U := by
  apply sum_nonneg
  intro T _
  unfold cost err
  split <;> positivity

lemma rem_mono (h : S ⊆ T) (U : SetN) : remain X Y D S U ≤ remain X Y D T U := by
  refine sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr h) ?_
  intro A _ _
  unfold cost err
  split <;> positivity

lemma rem_insert {l : ℕ} (hl : l ∉ S) :
    remain X Y D (insert l S) U = remain X Y D S U + remain X Y D S (insert l U) := by
  unfold remain
  rw [sum_powerset_insert hl]
  simp only [union_insert,insert_union]

lemma err_insert {l : ℕ} (hl : l ∉ S) :
    err X Y (insert l S) U ≤ err X Y S U + err X Y S (insert l U) := by
  unfold err
  rw [X.split _ _ l hl,Y.split _ _ l hl,sub_sub_sub_comm]
  exact abs_sub _ _

lemma mono {C' L' : ℕ} (h : Strong X Y Z D S C L) (hc : C ≤ C') (hl : L ≤ L') :
    Strong X Y Z D S C' L' := by
  intro k U hu hd hn
  exact h k U hu hd (le_trans (by gcongr) hn)

lemma exact_rem (hp : pure S) (hd : Disjoint S U) (hm : modP U * modP S ≤ D) :
    err X Y S U ≤ remain X Y D S U := by
  induction S using Finset.induction_on generalizing U with
  | empty =>
    simp only [modP,prod_empty,mul_one] at hm
    simp [remain,cost,show modP U ≤ D from hm]
  | @insert l S hl ih =>
    obtain ⟨h₁,h₂⟩ := disjoint_insert_left.mp hd
    have h₃ : Disjoint S (insert l U) := disjoint_insert_right.mpr ⟨hl,h₂⟩
    rw [rem_insert X Y hl]
    rw [show modP (insert l S) = l * modP S from prod_insert hl] at hm
    have h₄ := (hp l (mem_insert_self _ _)).pos
    have hp' : pure S := fun i hi => hp i (mem_insert_of_mem hi)
    have h₅ : modP U * modP S ≤ D := by
      have he : modP S ≤ l * modP S := Nat.le_mul_of_pos_left _ (by omega)
      exact (Nat.mul_le_mul_left _ he).trans hm
    refine (err_insert X Y hl).trans (add_le_add (ih hp' h₂ h₅) (ih hp' h₃ ?_))
    rw [show modP (insert l U)=l*modP U from prod_insert h₁,mul_comm l,mul_assoc]
    exact hm

end
end Barycenter.Weigh

-- WeighGrow
namespace Barycenter.Weigh
open Finset Real Filter Triple
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048
variable (X Y : Mass) {Z S T U : SetN} {D C L : ℕ}
def bump (T : SetN) := ∏ l∈T,(1+4*rate l)
def gain (T : SetN) := ∏ l∈T,(1-rate l)

lemma bump_ge (T : SetN) : 1 ≤ bump T :=
  one_le_prod₀ fun _ _ => le_add_of_nonneg_right (by unfold rate; positivity)

lemma extend {W : ℕ} (h : Good Y Z D) (ctrl : Strong X Y Z D S C L) (hc : 0 < C)
    (hsub : S ∪ T ⊆ Z) (dis : Disjoint S T) (hw : 0 < W) (hl : 1 ≤ L)
    (bound : ∀ l∈T,64 < l ∧ l ≤ W)
    (k : ℕ) (hu : U ⊆ Z) (hd : Disjoint (S ∪ T) U)
    (hn : modP U*C*(L*W)^k ≤ D) :
    (4:ℝ)^k * (err X Y (S∪T) U - remain X Y D (S∪T) U) ≤ 2*Y.val S U*bump T := by
  induction T using Finset.induction_on generalizing k U with
  | empty =>
    simp only [union_empty] at *
    have he : L ≤ L*W := Nat.le_mul_of_pos_right L hw
    have hh := ctrl k U hu hd (le_trans (by gcongr) hn)
    simp only [bump,prod_empty,mul_one]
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
        (bump_ge (insert l T))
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
      have eh := mul_le_mul_of_nonneg_right he' (show 0 ≤ bump T by linarith [bump_ge T])
      rw [union_insert,rem_insert X Y nmem]
      have eq : bump (insert l T)=(1+4*rate l)*bump T := prod_insert hl'
      rw [eq]
      have ee := mul_le_mul_of_nonneg_left (err_insert X Y (U:=U) nmem)
        (show 0 ≤ (4:ℝ)^(k+1) by positivity)
      rw [pow_succ] at ee e₁ ⊢
      linarith only [ee,e₁,e₂,eh]

end
end Barycenter.Weigh

-- WeighBlock
namespace Barycenter.Weigh
open Finset Real Filter Triple
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

lemma toll {T : Finset ℕ} {K : ℕ}
    (tiny : ∀ l ∈ T, rate l ≤ 1/16)
    (weight : 15/2*(∑ l ∈ T, rate l) + 1 ≤ 2*(K:ℝ)) :
    2 * bump T ≤ 4^K * gain T := by
  let f := rate
  have hf i : 0 ≤ f i := by unfold f rate; positivity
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

lemma mass_lower (h : Good Y Z D) (hsub : S∪T ⊆ Z) (dis : Disjoint S T)
    (hu : U ⊆ Z) (hd : Disjoint (S∪T) U) (hm : modP U ≤ D)
    (hb : ∀ l∈T,64 < l) : Y.val S U * gain T ≤ Y.val (S∪T) U := by
  induction T using Finset.induction_on with
  | empty => simp [gain]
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
    have hp : 0 ≤ 1-rate l := by
      rw [rate,sub_nonneg,div_le_iff₀ (by linarith : (0:ℝ) < l)]
      linarith
    have h₄ := ih (sub.trans hsub) (Disjoint.mono_right (subset_insert _ _) dis) hd'
      (fun i hi => hb i (mem_insert_of_mem hi))
    rw [union_insert,Y.split _ _ _ nmem,show gain (insert l T)=(1-rate l)*gain T from prod_insert hl]
    linarith [mul_le_mul_of_nonneg_right h₄ hp]

lemma block {W K : ℕ} (h : Good Y Z D) (ctrl : Strong X Y Z D S C L) (hc : 0 < C)
    (hsub : S ∪ T ⊆ Z) (dis : Disjoint S T) (hw : 0 < W) (hl : 1 ≤ L)
    (bound : ∀ l∈T,64 < l ∧ l ≤ W)
    (ht : 2*bump T ≤ 4^K * gain T) :
    Strong X Y Z D (S∪T) (C*(L*W)^K) (L*W) := by
  intro k U hu hd hn
  have hn' : modP U*C*(L*W)^(k+K) ≤ D := by
    rw [pow_add]
    exact le_trans (le_of_eq (by ring)) hn
  have hm : modP U ≤ D := (Nat.le_mul_of_pos_right _ hc).trans
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans hn')
  have he := extend X Y h ctrl hc hsub dis hw hl bound (k+K) hu hd hn'
  have ha := mass_lower Y h hsub dis hu hd hm (fun l h => (bound l h).1)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<4^K by positivity)
  rw [pow_add] at he
  linarith only [he,mul_le_mul_of_nonneg_left ht (Y.pos S U),
    mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (4:ℝ)^K)]

end
end Barycenter.Weigh

-- WeighLevels
namespace Barycenter.Weigh
open Finset Real Filter Triple
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048
open Sifting
variable (X Y : Mass) {Z : SetN} {D : ℕ}

lemma low {z k L : ℕ} {S : SetN} (hz : 2 ≤ z) (ok : pure S) (hi : ∀ l∈S,l ≤ z)
    (hh : ∀ l∈S,l ≤ 64) (hk : 64 ≤ k) (hl : 1 ≤ L) : Strong X Y Z D S (z^k) L := by
  intro a U _ hd hn
  have hs : S ⊆ Icc 1 64 := fun i h => mem_Icc.mpr ⟨(ok i h).pos,hh i h⟩
  have hc : S.card ≤ k := (card_le_card hs).trans ((by decide : (Icc 1 64).card ≤ 64).trans hk)
  have hp : modP S ≤ z^k := by
    refine (prod_le_prod₀ (fun _ _ => Nat.zero_le _) hi).trans ?_
    rw [prod_const]
    exact Nat.pow_le_pow_right (by omega) hc
  have hm : modP U*modP S ≤ D := (Nat.mul_le_mul_left _ hp).trans
    ((Nat.le_mul_of_pos_right _ (show 0 < L^a from by positivity)).trans hn)
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr (exact_rem X Y ok hd hm))).trans (Y.pos S U)

theorem all_levels (h : Good Y Z D) (z : ℕ) (S : SetN) (hz : 2 ≤ z)
    (ok : pure S) (hi : ∀ l∈S,l ≤ z) (hsub : S ⊆ Z) :
    Strong X Y Z D S (z^128) (z^2) := by
  induction z using Nat.strong_induction_on generalizing S with
  | ind z ih =>
    by_cases small : z ≤ 64
    · exact low X Y hz ok hi (fun l h => (hi l h).trans small) (by decide) (one_le_pow₀ (by omega))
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
    have ih' : Strong X Y Z D P (z^64) z := by
      have htop : ∀ l ∈ P, l ≤ max 64 z.sqrt := fun l h => (mem_filter.mp h).2
      have hgood : pure P := fun l h => ok l (hP h)
      by_cases sh : z.sqrt ≤ 64
      · simp only [max_eq_left sh] at htop
        exact low X Y hz hgood (fun l h => hi l (hP h)) htop (by decide) (by omega)
      simp only [max_eq_right (not_le.mp sh).le] at htop
      have h := ih z.sqrt (Nat.sqrt_lt_self (by omega)) P hs hgood htop (hP.trans hsub)
      exact mono X Y h (by rw [show 128=2*64 by decide,pow_mul]; gcongr) hsq
    have lo (l : ℕ) (hl : l ∈ T) : 64 < l := (le_max_left _ _).trans_lt (ht l hl)
    have bound : ∀ l ∈ T, l ≤ z := fun l h => hi l (hT h)

    have h₄ (l : ℕ) (_ : l∈T) : rate l ≤ 4/(l:ℝ) := le_rfl
    have tiny (l : ℕ) (hl : l∈T) : rate l ≤ 1/16 := by
      have h₁ : (64:ℝ) < l := by exact_mod_cast lo l hl
      refine (h₄ l hl).trans ?_
      rw [div_le_iff₀ (by linarith : 0 < (l:ℝ))]
      linarith
    have light : ∑ l ∈ T, rate l ≤ 26/5 := by
      have hh := high_harmonic (by omega : 64 < z) T (fun l h => ok l (hT h))
        (fun l h => (le_max_right _ _).trans_lt (ht l h)) bound lo
      rw [← Rat.cast_le (K:=ℝ)] at hh
      push_cast at hh
      refine (sum_le_sum h₄).trans ?_
      have e (l : ℕ) : 4/(l:ℝ) = 4*(1/l) := by ring
      simp_rw [e]
      rw [← mul_sum]
      linarith
    have hb := block X Y (K:=20) h ih' (by positivity)
      (show P∪T ⊆ Z from eq ▸ hsub)
      disjoint_sdiff (by omega : 0 < z)
      (by omega) (fun l h => ⟨lo l h,bound l h⟩) (toll tiny (by push_cast; linarith))
    rw [eq,← sq z,← pow_mul,← pow_add] at hb
    exact mono X Y hb (Nat.pow_le_pow_right (by omega) (by decide)) le_rfl


theorem lower (h : Good Y Z D) (z : ℕ) (hz : 2 ≤ z) (ok : pure Z)
    (hi : ∀ l∈Z,l ≤ z) (hd : z^130 ≤ D) :
    (3/4:ℝ)*Y.val Z ∅ ≤ X.val Z ∅ + remain X Y D Z ∅ := by
  have he := all_levels X Y h z Z hz ok hi (Subset.refl _) 1 ∅ (empty_subset _) (disjoint_empty_right _)
    (by simpa [modP,← pow_add] using hd)
  simp only [err,pow_one] at he
  linarith [neg_le_abs (X.val Z ∅ - Y.val Z ∅)]

end
end Barycenter.Weigh

-- WeighModel
namespace Barycenter.Weigh
open Finset Real Filter Triple
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

lemma real_density (S : SetN) : 0 ≤ localDensity S := by
  apply prod_nonneg
  intro i _
  by_cases hi : i=0
  · simp [hi]
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ i by omega)))

def productModel (W : ℝ) (hw : 0 ≤ W) : Mass where
  val S U := if Disjoint S U then W * localDensity S / (modP U:ℝ) else 0
  pos S U := by
    have := real_density S
    split <;> positivity
  split S U l hl := by
    by_cases he : l∈U
    · rw [insert_eq_of_mem he,sub_self,ite_eq_right (by simp [disjoint_insert_left,he])]
    by_cases hd : Disjoint S U
    · rw [ite_eq_left (disjoint_insert_left.mpr ⟨he,hd⟩),ite_eq_left hd,
        ite_eq_left (disjoint_insert_right.mpr ⟨hl,hd⟩),localDensity,prod_insert hl,
        show modP (insert l U)=l*modP U from prod_insert he,Nat.cast_mul]
      unfold localDensity
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    simp [disjoint_insert_left,disjoint_insert_right,hd]

lemma product_good {W : ℝ} (hw : 0 ≤ W) (Z : SetN) (D : ℕ) :
    Good (productModel W hw) Z D := by
  intro S U _ _ hd _ l _ hl hu _
  have he : Disjoint S (insert l U) := disjoint_insert_right.mpr ⟨hl,hd⟩
  simp only [productModel,ite_eq_left he,ite_eq_left hd,rate]
  rw [show modP (insert l U)=l*modP U from prod_insert hu,Nat.cast_mul]
  have hp := real_density S
  rw [show W*localDensity S/((l:ℝ)*modP U) =
    (1/(l:ℝ))*(W*localDensity S/modP U) by simp only [div_eq_mul_inv,mul_inv_rev]; ring]
  gcongr
  norm_num

def trials (D : ℕ) (S : SetN) := S.powerset.filter fun U => modP U ≤ D

lemma remain_empty (X Y : Mass) (D : ℕ) (Z : SetN) :
    remain X Y D Z ∅ = ∑ U∈trials D Z, err X Y ∅ U := by
  simp [remain,trials,sum_filter,cost]

theorem medium_lower {Z : SetN} {R D : ℕ} (hr : 16 ≤ R) (hp : pure Z)
    (hz : ∀ i∈Z,16 < i ∧ i ≤ R) (hd : R^130 ≤ D) (X : Mass) :
    X.val ∅ ∅/(36*(log R)^4) ≤ X.val Z ∅ +
      ∑ U∈trials D Z,|X.val ∅ U-X.val ∅ ∅/(modP U:ℝ)| := by
  have h := lower X _ (product_good (X.pos ∅ ∅) Z D) R (by omega) hp
    (fun i hi => (hz i hi).2) hd
  rw [remain_empty] at h
  simp only [err,productModel,disjoint_empty_right,disjoint_empty_left,ite_true] at h
  have he : localDensity ∅=1 := prod_empty
  have he' : modP ∅=1 := prod_empty
  rw [he',Nat.cast_one,div_one] at h
  simp only [he,mul_one] at h
  refine le_trans ?_ h
  have hl : 1/(27*(log R)^4) ≤ localDensity Z := by
    refine (Sifting.high_density Z hr hp (fun i hi => (hz i hi).1) (fun i hi => (hz i hi).2)).trans ?_
    refine prod_le_prod₀ ?_ ?_
    · intro i hi
      have hh : (16:ℝ) < i := by exact_mod_cast (hz i hi).1
      rw [sub_nonneg,div_le_iff₀ (by linarith : (0:ℝ) < i)]
      linarith
    intro i _
    apply sub_le_sub_left
    rw [← one_div]
    gcongr
    norm_num
  rw [show X.val ∅ ∅/(36*(log R)^4) = 3/4 * (X.val ∅ ∅ * (1/(27*(log R)^4))) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (X.pos _ _)) (by norm_num)

end
end Barycenter.Weigh

-- WeighPlane
namespace Barycenter.Weigh
open Finset Real Filter Triple
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048
open Barycenter.Cube

def validHit (H n : ℕ) (S U : SetN) :=
  (∀ p∈S, ¬n ≡ H [MOD p]) ∧ (∀ p∈U,n ≡ H [MOD p])

def measured {ι : Type} (I : Finset ι) (w : ι → ℝ) (hw : ∀ i∈I, 0 ≤ w i)
    (n : ι → ℕ) (H : ℕ) (P : SetN) : Mass where
  val S U := ∑ i∈I, w i * test (validHit H (n i) (P∪S) U)
  pos S U := by
    refine sum_nonneg fun i hi => mul_nonneg (hw i hi) ?_
    unfold test
    split <;> norm_num
  split S U l _ := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← mul_sub]
    congr 1
    by_cases h : n i ≡ H [MOD l]
    · simp [validHit,test,union_insert,h]
    simp [validHit,test,union_insert,h]

lemma include_sum (X : Mass) (S U : SetN) :
    X.val S U = ∑ T∈S.powerset,(-1:ℝ)^T.card * X.val ∅ (U∪T) := by
  induction S using Finset.induction_on generalizing U with
  | empty => simp
  | @insert l S hl ih =>
    rw [X.split S U l hl,ih U,ih (insert l U),sum_powerset_insert hl,sub_eq_add_neg,← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro T ht
    have hn : l∉T := fun h => hl (mem_powerset.mp ht h)
    rw [card_insert_of_notMem hn,pow_succ,insert_union,union_insert]
    ring

lemma force_iff {U : SetN} (hp : pure U) (n H : ℕ) :
    validHit H n ∅ U ↔ n ≡ H [MOD modP U] := by
  simp only [validHit,notMem_empty,IsEmpty.forall_iff,implies_true,true_and]
  rcases le_total n H with h|h
  · simp only [Nat.modEq_iff_dvd' h,dividing hp]
  rw [Nat.ModEq.comm (a:=n) (b:=H)]
  simp only [Nat.modEq_iff_dvd' h,dividing hp]
  exact forall_congr' fun i => forall_congr' fun _ =>
    Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' h)

def prism (N : ℕ) := pairs N ×ˢ range N
abbrev Index := PairNat × ℕ
def value (x : Index) := x.2+x.1.1+x.1.2
def density (A B C : ℕ → ℕ → ℝ) (x : Index) :=
  A x.1.1 x.1.2 * (B x.2 x.1.2 * C x.2 x.1.1)

structure Plane (N H : ℕ) where
  A : ℕ → ℕ → ℝ
  B : ℕ → ℕ → ℝ
  C : ℕ → ℕ → ℝ
  pos : ∀ x∈prism N,0 ≤ density A B C x
  early : ∀ x∈prism N,value x ≤ H → density A B C x=0

variable {N H : ℕ}

def Plane.raw (J : Plane N H) := measured (prism N) _ J.pos value H ∅
def Plane.thin (J : Plane N H) (P : SetN) := measured (prism N) _ J.pos value H P

lemma Plane.forced (J : Plane N H) {U : SetN} (hu : pure U) :
    J.raw.val ∅ U = corr N J.A J.B J.C (hit (modP U) H) := by
  simp only [raw,measured,prism,sum_product,empty_union,corr,mul_sum,density,value]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro i _
  rw [show test (validHit H (i+x.1+x.2) ∅ U) = hit (modP U) H (i+x.1+x.2) from
    by unfold hit;rw [force_iff hu]]
  ring

lemma Plane.diff (J : Plane N H) {U T : SetN} (hu : pure U) (ht : pure T) :
    J.raw.val ∅ (U∪T) - J.raw.val ∅ T/(modP U:ℝ) =
    Barycenter.Cube.discrepancy N J.A J.B J.C H (modP T) (modP U) := by
  have hh : pure (U∪T) := fun i hi => (mem_union.mp hi).elim (hu i) (ht i)
  rw [J.forced ht,J.forced hh]
  unfold Barycenter.Cube.discrepancy corr
  simp only [sum_div,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro i _
  have he (n : ℕ) : hit (modP (U ∪ T)) H n = hit (modP T) H n * hit (modP U) H n := by
    unfold hit
    rw [test_mul,← force_iff hh,← force_iff ht,← force_iff hu]
    congr 1
    simp only [validHit,Finset.forall_mem_union]
    apply propext
    tauto
  rw [he,Barycenter.Cube.residual]
  ring

end
end Barycenter.Weigh

-- WeighRows
namespace Barycenter.Weigh
open Finset Real Filter Triple
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048
open Barycenter.Cube
variable {N H : ℕ} {J : Plane N H} {X Y Z : ℝ}

structure Bound (J : Plane N H) (X Y Z : ℝ) : Prop where
  x : 0 ≤ X
  y : 0 ≤ Y
  z : 0 ≤ Z
  ha : uniform N J.A X
  hb : uniform N J.B Y
  hc : uniform N J.C Z

lemma Bound.row (h : Bound J X Y Z) (u : Index) (hu : u∈prism N) :
    density J.A J.B J.C u ≤ X*Y*Z := by
  obtain ⟨hu,hi⟩ := mem_product.mp hu
  obtain ⟨hj,hk⟩ := mem_product.mp hu
  refine (le_abs_self _).trans ?_
  rw [density,abs_mul,abs_mul,mul_assoc X]
  exact mul_le_mul (h.ha _ hj _ hk) (mul_le_mul (h.hb _ hi _ hk)
    (h.hc _ hi _ hj) (abs_nonneg _) h.y) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h.x

def goodIndices (N H d : ℕ) (u : PairNat) := (range N).filter fun i =>
  H < i+u.1+u.2 ∧ i+u.1+u.2 ≡ H [MOD d]

lemma indices_count {d : ℕ} (hd : 0 < d) (u : PairNat) (hu : u∈pairs N) :
    (goodIndices N H d u).card ≤ 3*N/d := by
  obtain ⟨hj,hk⟩ := mem_product.mp hu
  rw [mem_range] at hj hk
  have he (i : ℕ) (hi : i∈goodIndices N H d u) :
      1 ≤ (i+u.1+u.2-H)/d ∧ (i+u.1+u.2-H)/d ≤ 3*N/d ∧
        d*((i+u.1+u.2-H)/d)=i+u.1+u.2-H ∧ H < i+u.1+u.2 := by
    obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    have hv := (Nat.modEq_iff_dvd' h₁.le).mp h₂.symm
    refine ⟨(Nat.le_div_iff_mul_le hd).mpr ?_,Nat.div_le_div_right (by omega),Nat.mul_div_cancel' hv,h₁⟩
    rw [one_mul]
    exact Nat.le_of_dvd (by omega) hv
  rw [← show (Icc 1 (3*N/d)).card = 3*N/d from by simp]
  apply card_le_card_of_injOn (fun i => (i+u.1+u.2-H)/d)
    (fun i hi => mem_Icc.mpr ⟨(he i hi).1,(he i hi).2.1⟩)
  intro i hi j hj h
  have h₁ := he i hi
  have h₂ := he j hj
  have := congrArg (fun a : ℕ => d*a) h
  dsimp at this
  omega

lemma force_upper (h : Bound J X Y Z) {U : SetN} (hu : pure U) :
    J.raw.val ∅ U ≤ 3*(N:ℝ)^3*(X*Y*Z)/(modP U:ℝ) := by
  have hd := mod_pos hu
  have hp : 0 ≤ X*Y*Z := mul_nonneg (mul_nonneg h.x h.y) h.z
  have he (u : PairNat) (hu' : u∈pairs N) :
      ∑ i∈range N, density J.A J.B J.C (u,i) * test (validHit H (value (u,i)) ∅ U) ≤
        (3*(N:ℝ)/(modP U:ℝ))*(X*Y*Z) := by
    have ht : ((goodIndices N H (modP U) u).card:ℝ) ≤ 3*(N:ℝ)/(modP U:ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast (Nat.le_div_iff_mul_le hd).mp (indices_count (H:=H) hd u hu')
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht hp)
    rw [← nsmul_eq_mul,← sum_const,goodIndices,sum_filter]
    apply sum_le_sum
    intro i hi
    have he : (u,i)∈prism N := mem_product.mpr ⟨hu',hi⟩
    rw [force_iff hu]
    by_cases hv : H < value (u,i)
    · by_cases hn : value (u,i) ≡ H [MOD modP U]
      · rw [ite_eq_left (show H < i+u.1+u.2 ∧ i+u.1+u.2 ≡ H [MOD modP U] from ⟨hv,hn⟩)]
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

end
end Barycenter.Weigh

-- WeighPacked
namespace Barycenter.Weigh
open Finset Real Filter Triple
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048
open Barycenter.Cube
variable {N H : ℕ} {J : Plane N H} {X Y Z : ℝ}


def medium (Z : SetN) (z R : ℕ) := pure Z ∧ ∀ p∈Z,z < p ∧ p ≤ R
def splitSmall (z : ℕ) (V : SetN) := modP (V∩z.primesLE)
def splitBig (z : ℕ) (V : SetN) := modP (V \ z.primesLE)
def join (x : SetN × SetN) := x.1 ∪ x.2
def tuples (Z : SetN) (E z k : ℕ) := trials E Z ×ˢ light z k
def packed (Z : SetN) (E z k : ℕ) := (tuples Z E z k).image join
variable {P : SetN} {z R k E : ℕ}

lemma medium.info (h : medium P z R) {U : SetN} (hu : U ∈ trials E P) :
    pure U ∧ (∀ p∈U,z < p ∧ p ≤ R) ∧ modP U ≤ E := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
  have hs := mem_powerset.mp h₁
  exact ⟨fun i hi => h.1 i (hs hi),fun i hi => h.2 i (hs hi),h₂⟩

lemma medium.disj (h : medium P z R) {U T : SetN} (hu : U∈trials E P)
    (ht : T∈z.primesLE.powerset) : Disjoint T U := by
  refine disjoint_left.mpr ?_
  intro i hi hv
  exact ((h.info hu).2.1 i hv).1.not_ge (Nat.mem_primesLE.mp (mem_powerset.mp ht hi)).1

lemma medium.recover (h : medium P z R) {x : SetN × SetN} (hx : x ∈ tuples P E z k) :
    join x ∩ z.primesLE = x.2 ∧ join x \ z.primesLE = x.1 := by
  obtain ⟨hu,ht⟩ := mem_product.mp hx
  have he (i : ℕ) (hi : i∈x.1) : i∉z.primesLE :=
    fun h₁ => ((h.info hu).2.1 i hi).1.not_ge (Nat.mem_primesLE.mp h₁).1
  have ht' := mem_powerset.mp (mem_filter.mp ht).1
  have hf (i : ℕ) : i∈x.2 → i∈z.primesLE := fun hi => ht' hi
  constructor
  · ext i
    rw [join,mem_inter,mem_union]
    specialize he i
    specialize hf i
    tauto
  ext i
  rw [Finset.mem_sdiff,join,mem_union]
  specialize he i
  specialize hf i
  tauto

lemma medium.inj (h : medium P z R) : Set.InjOn join (tuples P E z k) := by
  intro x hx y hy he
  have h₁ := h.recover hx
  have h₂ := h.recover hy
  rw [he] at h₁
  exact Prod.ext (h₁.2.symm.trans h₂.2) (h₁.1.symm.trans h₂.1)

lemma medium.nice (h : medium P z R) (hz : z ≤ R) (he : z^k*E ≤ R) :
    nice R z (packed P E z k) (splitSmall z) (splitBig z) := by
  intro V hV
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hV
  unfold splitSmall splitBig
  rw [(h.recover hx).1,(h.recover hx).2]
  obtain ⟨hu,ht⟩ := mem_product.mp hx
  obtain ⟨hu',h₁,h₂⟩ := h.info hu
  obtain ⟨ht,h₃⟩ := mem_filter.mp ht
  have ht' := all_pure ht
  have hd := h.disj hu ht
  have hq : modP (join x) = modP x.2*modP x.1 := by
    unfold modP join
    rw [union_comm,prod_union hd]
  refine ⟨?_,hq.symm,mod_pos ht',mod_pos hu',?_,?_,hq.le.trans ((Nat.mul_le_mul h₃ h₂).trans he)⟩
  · exact mem_powerset.mpr (union_subset
      (fun p hp => Nat.mem_primesLE.mpr ⟨(h₁ p hp).2,hu' p hp⟩)
      ((mem_powerset.mp ht).trans (Nat.primesLE_mono hz)))
  · apply Nat.coprime_prod_left_iff.mpr
    intro i hi
    apply Nat.coprime_prod_right_iff.mpr
    intro j hj
    exact (Nat.coprime_primes (ht' i hi) (hu' j hj)).mpr fun h =>
      disjoint_left.mp hd hi (h.symm ▸ hj)
  intro p hp hdiv
  have hh : p∈x.1 := by
    rw [← factors hu']
    exact Nat.mem_primeFactors.mpr ⟨hp,hdiv,(mod_pos hu').ne'⟩
  exact (h₁ p hh).1.le

end
end Barycenter.Weigh

-- WeighShort
namespace Barycenter.Weigh
open Finset Real Filter Triple
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048
open Barycenter.Cube
variable {N H : ℕ} {J : Plane N H} {X Y Z : ℝ}

variable {P : SetN} {z R k E : ℕ}

def delta (J : Plane N H) (U T : SetN) :=
  |J.raw.val ∅ (U∪T) - J.raw.val ∅ T/(modP U:ℝ)|

lemma short_sum (h : medium P z R) (hz : 0 < z) (hr : 16 ≤ R)
    (hzr : z ≤ R) (he : z^k*E ≤ R) (hs : 6000*z*(R^8)^2 ≤ N) (hb : Bound J X Y Z) :
    (∑ U∈trials E P,∑ T∈light z k,delta J U T)^8 ≤
      (N:ℝ)^24*(X*Y*Z)^8*(256*Real.exp 4352)*(log R)^256/z := by
  have ht := total_discrepancy hb.ha hb.hb hb.hc (h.nice hzr he) hz hr hs H
  rw [packed,sum_image h.inj] at ht
  have heq : (∑ U∈trials E P,∑ T∈light z k,delta J U T) =
      ∑ x∈tuples P E z k,|Barycenter.Cube.discrepancy N J.A J.B J.C H
        (splitSmall z (join x)) (splitBig z (join x))| := by
    rw [← sum_product']
    apply sum_congr rfl
    intro x hx
    obtain ⟨hu,ht⟩ := mem_product.mp hx
    unfold splitSmall splitBig delta
    rw [(h.recover hx).1,(h.recover hx).2,J.diff (h.info hu).1 (all_pure (mem_filter.mp ht).1)]
  rwa [heq]

lemma tail_sum {U : SetN} (h : medium P z R) (hu : U∈trials E P)
    (hz : 16 ≤ z) (k : ℕ) (hb : Bound J X Y Z) :
    ∑ T∈heavy z k,delta J U T ≤
      6*(N:ℝ)^3*(X*Y*Z)*tail z k * (1/modP U:ℝ) := by
  have hu' := (h.info hu).1
  have hp := mul_nonneg (mul_nonneg hb.x hb.y) hb.z
  rw [mul_right_comm _ (tail z k)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rankin hz) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro T ht
  have ht' := (mem_filter.mp ht).1
  have ht₁ := all_pure ht'
  have hj : pure (U∪T) := fun i hi => (mem_union.mp hi).elim (hu' i) (ht₁ i)
  have he : modP (U∪T) = modP U * modP T := prod_union (h.disj hu ht').symm
  unfold delta
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (J.raw.pos _ _),abs_of_nonneg (div_nonneg (J.raw.pos _ _) (Nat.cast_nonneg _))]
  refine (add_le_add (force_upper hb hj) (div_le_div_of_nonneg_right
    (force_upper hb ht₁) (by positivity : 0 ≤ (modP U:ℝ)))).trans_eq ?_
  rw [he,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end Barycenter.Weigh

-- WeighThin
namespace Barycenter.Weigh
open Finset Real Filter Triple
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048
open Barycenter.Cube
variable {N H : ℕ} {J : Plane N H} {X Y Z : ℝ}

variable {P : SetN} {z R k E : ℕ}

lemma trial_harmonic (h : medium P z R) (hr : 16 ≤ R) :
    ∑ U∈trials E P,1/(modP U:ℝ) ≤ Real.exp 17 * log R := by
  have hh := BV.crude hr le_rfl
  have hp : 0 < log R := log_pos (by exact_mod_cast (show 1 < R by omega))
  have hs : trials E P ⊆ R.primesLE.powerset := fun U hu =>
    mem_powerset.mpr fun i hi => Nat.mem_primesLE.mpr
      ⟨((h.info hu).2.1 i hi).2,(h.info hu).1 i hi⟩
  calc
    _ ≤ ∑ U∈R.primesLE.powerset,1/(modP U:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ = ∏ p∈R.primesLE,(1+1/(p:ℝ)) := by
      rw [prod_one_add]
      apply sum_congr rfl
      intro T _
      simp only [modP,Nat.cast_prod,prod_div_distrib,prod_const_one]
    _ ≤ ∏ p∈R.primesLE,Real.exp (1/(p:ℝ)) := by
      refine prod_le_prod₀ (fun _ _ => by positivity) (fun p _ => ?_)
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ Real.exp (17+log (log R)) := by rw [← Real.exp_sum];exact Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add,Real.exp_log hp]

lemma thin_comparison (J : Plane N H) (z : ℕ) (U : SetN) :
    |(J.thin z.primesLE).val ∅ U - (J.thin z.primesLE).val ∅ ∅/(modP U:ℝ)| ≤
      ∑ T∈z.primesLE.powerset,delta J U T := by
  have he (V : SetN) : (J.thin z.primesLE).val ∅ V = J.raw.val z.primesLE V := by
    simp [Plane.thin,Plane.raw,measured]
  rw [he,he,include_sum,include_sum,sum_div,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun T _ => ?_
  rw [empty_union,mul_div_assoc,← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact le_rfl

def loss (J : Plane N H) (P : SetN) (E z k : ℕ) :=
  ∑ U∈trials E P,∑ T∈light z k,delta J U T
def price (N R z k : ℕ) (X Y Z : ℝ) :=
  6*(N:ℝ)^3*(X*Y*Z)*tail z k * (Real.exp 17 * log R)

theorem thin_lower (h : medium P z R) (hz : 16 ≤ z) (hr : 16 ≤ R) (hzr : z ≤ R)
    (he : z^k*E ≤ R) (hs : 6000*z*(R^8)^2 ≤ N) (hb : Bound J X Y Z)
    {w : ℕ} (hw : 16 ≤ w) (hw' : ∀ i∈P,i ≤ w) (hd : w^130 ≤ E) :
    (J.thin z.primesLE).val ∅ ∅/(36*(log w)^4) ≤ (J.thin z.primesLE).val P ∅ +
       (loss J P E z k + price N R z k X Y Z) ∧
    (loss J P E z k)^8 ≤ (N:ℝ)^24*(X*Y*Z)^8*(256*Real.exp 4352)*(log R)^256/z := by
  have hp := mul_nonneg (mul_nonneg hb.x hb.y) hb.z
  have ht := tail_pos z k
  refine ⟨?_,short_sum h (by omega) hr hzr he hs hb⟩
  refine (medium_lower hw h.1 (fun i hi => ⟨hz.trans_lt (h.2 i hi).1,hw' i hi⟩)
    hd (J.thin z.primesLE)).trans (add_le_add_right ?_ _)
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

end
end Barycenter.Weigh
#print axioms Barycenter.Weigh.lower
#print axioms Barycenter.Weigh.medium_lower
#print axioms Barycenter.Weigh.Plane.diff
#print axioms Barycenter.Weigh.force_upper
#print axioms Barycenter.Weigh.short_sum
#print axioms Barycenter.Weigh.tail_sum
#print axioms Barycenter.Weigh.thin_lower
