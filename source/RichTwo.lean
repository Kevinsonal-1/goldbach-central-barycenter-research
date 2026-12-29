-- Partial result, conditional on Five.Input3 and Chen.Signal.
-- Adapts ../barycenter/ChenSwitch.lean, ChenBoard2.lean, ChenSelect.lean and ../barycenter-paths/RichThree.lean.
-- Repeated application of the switched sieve with a cardinality budget for surviving labels.
import ChenSelect

-- RichLocal
namespace Barycenter.BranchTwo
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y A i : ℕ} {F : Finset PairNat}
variable {κ σ ρ : ℝ}

def seats (m y w : ℕ) := (range m).filter fun q =>
  ∃ r : ℕ, Pair m q ∧ r < m ∧ r.Prime ∧ q ≠ r ∧ Mid m q ∧ q+r=y ∧
    Rough w.primesLE (m-r) ∧ (m-r).primeFactorsList.length ≤ 2

def tickets (t m y : ℕ) := (range m).filter fun q =>
  ∃ r : ℕ, Pair m q ∧ r < m ∧ r.Prime ∧ q ≠ r ∧ Mid m q ∧ q+r=y ∧ Strict2 t (m-r)

lemma turn (ht : t < (w+1)^12) : seats m y w ⊆ tickets t m y := by
  intro q h
  obtain ⟨hm,r,hq,hr,hr',hd,hc,he,hp,hs⟩ := mem_filter.mp h
  have hg (l : ℕ) (hl : Nat.Prime l) (hu : l ∣ m-r) : w+1 ≤ l :=
    lt_of_not_ge (fun hlt => hp.2 l (Nat.mem_primesLE.mpr ⟨hlt,hl⟩) hu)
  exact mem_filter.mpr ⟨hm,r,hq,hr,hr',hd,hc,he,hp.1,hs,
    fun p h₁ h₂ => ht.trans_le (Nat.pow_le_pow_left (hg p h₁ h₂) _)⟩

def allowance (t : ℕ) : ℝ := (t:ℝ)/(log t)^12

def rich (t m y : ℕ) : Prop := allowance t < ((tickets t m y).card:ℝ)+1

lemma not_rich {t m y w : ℕ} (ht : t < (w+1)^12) (h : ¬rich t m y) :
    ((seats m y w).card:ℝ)+1 ≤ allowance t :=
  (add_le_add_left (Nat.cast_le.mpr (card_le_card (turn ht))) 1).trans (le_of_not_gt h)




lemma seat_defect (h : Triple.box t u m y) (hi : i∈Triple.segment t u)
    (ht : 20*t < w^3) (hn : i∉seats m y z)
    (he : i≠y/2) (hf : trueW A m y i ≠ 0) (hh : validHit y (m+i) z.primesLE ∅) :
    (2:ℝ) ≤ (∑ p∈band z w,test (validHit y (m+i) z.primesLE {p})) +
      2*(∑ p∈band z w,test (validHit y (m+i) ∅ {p*p})) + test (tripleProduct z w (m-(y-i))) := by
  obtain ⟨_,hm,hy,hc,_,_,hr,hl⟩ := inside h hi
  have hd (p : ℕ) (hp : p ∣ m-(y-i)) : m+i ≡ y [MOD p] :=
    ((Nat.modEq_iff_dvd' (by omega : y ≤ m+i)).mpr
      (by rwa [show m+i-y=m-(y-i) by omega])).symm
  have hv (p : ℕ) (hp : p ∣ m-(y-i)) : validHit y (m+i) z.primesLE {p} := ⟨hh.1,by simp [hd p hp]⟩
  have hu : Rough z.primesLE (m-(y-i)) := ⟨hl,fun p hp hv => hh.1 p hp (hd p hv)⟩
  have hlo : 2 < (m-(y-i)).primeFactorsList.length := by
    by_contra! hs
    apply hn
    unfold trueW at hf
    obtain ⟨ha,h₃⟩ := mul_ne_zero_iff.mp hf
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ha
    exact mem_filter.mpr ⟨mem_range.mpr hm,y-i,⟨hm,prime_of_weight (norm_ne_zero_iff.mp h₁),
      prime_of_weight (norm_ne_zero_iff.mp h₂)⟩,hr,prime_of_weight (norm_ne_zero_iff.mp h₃),
        by omega,hc,by omega,hu,hs⟩
  have ht' := ((Nat.sub_le m (y-i)).trans h.2.2.1).trans_lt ht
  have hs := mul_nonneg (by norm_num : (0:ℝ)≤2)
    (sum_nonneg (s:=band z w) (fun p _ => test_pos (validHit y (m+i) ∅ {p*p})))
  rcases detect hu ht' hlo with ⟨p,hp,hd'⟩|⟨p,hp,q,hq,hne,dp,dq⟩|⟨⟨p,hp,dp⟩,htt⟩
  · refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (sum_nonneg fun _ _ => test_pos _) ?_)
      (test_pos _)
    have h₀ : validHit y (m+i) ∅ {p*p} := by simp [validHit,hd _ hd']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum
      (f:=fun l => test (validHit y (m+i) ∅ {l*l})) (fun _ _ => test_pos _) hp) (by norm_num : (0:ℝ)≤2))
    rw [test,ite_eq_left h₀,mul_one]
  · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (two_test _ p q hp hq hne (hv p dp) (hv q dq)) hs) (test_pos _)
  have hw := single_le_sum (f:=fun l => test (validHit y (m+i) z.primesLE {l}))
    (fun _ _ => test_pos _) hp
  rw [test,ite_eq_left (hv p dp)] at hw
  rw [show test (tripleProduct z w (m-(y-i)))=1 from ite_eq_left htt]
  linarith only [hw,hs]

theorem seat_row (h : Triple.box t u m y) (ht : 20*t < w^3) (hn : ((seats m y z).card:ℝ)+1 ≤ allowance t)
    (A : ℕ) : signed (trueMass u t m y A) z.primesLE (band z w) ≤
      2*scaleFactor t*allowance t + 2*repeats (trueMass u t m y A) z w + defectSum u t m y A z w := by
  have hp := log_nonneg (by exact_mod_cast (show 1 ≤ t by have := h.1;omega) : (1:ℝ) ≤ t)
  have hn' : 0 ≤ scaleFactor t := by unfold scaleFactor;positivity
  let D := insert (y/2) (seats m y z)
  have hD : (D.card:ℝ) ≤ allowance t := by
    refine le_trans ?_ hn
    exact_mod_cast (card_insert_le (y/2) (seats m y z))
  have hd : (∑ i∈Triple.segment t u,if i∈D then 2*scaleFactor t else 0) ≤
      2*scaleFactor t*allowance t := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans ?_ hD
    exact Nat.cast_le.mpr (card_le_card (fun i hi => (mem_filter.mp hi).2))
  refine le_trans ?_ (add_le_add_left (add_le_add_left hd _) _)
  simp only [signed,repeats,trueMass,measured,empty_union,defectSum]
  conv_lhs =>
    rhs
    rw [sum_comm]
  conv_rhs =>
    lhs
    rhs
    rhs
    rw [sum_comm]
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← mul_sum,← mul_sum]
  have hh' : 0 ≤ trueW A m y i := by unfold trueW;positivity
  have hpos (S : SetN) (f : ℕ → ℕ) : 0 ≤ trueW A m y i *
      ∑ l∈band z w,test (validHit y (m+i) S {f l}) :=
    mul_nonneg hh' (sum_nonneg fun _ _ => test_pos _)
  have ha := hpos z.primesLE id
  have hb := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hpos ∅ (fun l => l*l))
  have hc := mul_nonneg hh' (test_pos (tripleProduct z w (m-(y-i))))
  by_cases hh : validHit y (m+i) z.primesLE ∅
  · rw [show test (validHit y (m+i) z.primesLE ∅)=1 from ite_eq_left hh,mul_one]
    split
    next =>
      refine (sub_le_self _ ha).trans (le_add_of_le_of_nonneg
        (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hb) hc)
      obtain ⟨h₁,_,_,_,h₂,h₃,_⟩ := inside h hi
      have hs := psmall h.1 A
      unfold trueW scaleFactor
      rw [pow_succ,pow_two]
      exact mul_le_mul (mul_le_mul (hs _ h₁) (hs _ h₂) (norm_nonneg _) (by positivity))
        (hs _ h₃) (norm_nonneg _) (by positivity)
    next he =>
      by_cases hf : trueW A m y i=0
      · simp [hf]
      have hn' := not_or.mp (mt mem_insert.mpr he)
      have hδ := mul_le_mul_of_nonneg_left (seat_defect h hi ht hn'.2 hn'.1 hf hh) hh'
      linarith only [hδ]
  rw [show test (validHit y (m+i) z.primesLE ∅)=0 from ite_eq_right hh,mul_zero,mul_zero]
  exact (sub_nonpos.mpr ha).trans (add_nonneg (add_nonneg (by split <;> positivity) hb) hc)

#print axioms seat_row
end
end Barycenter.BranchTwo


-- RichSwitch
namespace Barycenter.BranchTwo
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y A i : ℕ} {F : Finset PairNat}
variable {κ σ ρ : ℝ}

lemma seat_board (h : Board t u F) (ht : 20*t < w^3)
    (hn : ∀ x∈F,((seats x.1 x.2 z).card:ℝ)+1 ≤ allowance t) (A : ℕ) (hb : b ≤ z) :
    signed ((boardPlane h A).thin b.primesLE) (z.primesLE \ b.primesLE) (band z w) ≤
      (F.card:ℝ)*(2*scaleFactor t*allowance t)+2*repeats (boardPlane h A).raw z w+
        ∑ x∈F,defectSum u t x.1 x.2 A z w := by
  have hh := sum_le_sum (s:=F) fun x hx => seat_row (h x hx).1 ht (hn x hx) A
  simp only [signed,repeats,sum_sub_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  conv_lhs at hh =>
    rhs
    rw [sum_comm]
  conv_rhs at hh =>
    lhs
    rhs
    rhs
    rw [sum_comm]
  simp only [signed,repeats,split_any,union_sdiff_of_subset (Nat.primesLE_mono hb),full_any]
  linarith only [hh]


theorem seat_switch (h : Board t u F) (ht : 16 ≤ t) (hu : u ≤ 12*t)
    (hx : 20*t < w^3) (hn : ∀ x∈F,((seats x.1 x.2 z).card:ℝ)+1 ≤ allowance t)
    (A : ℕ) (hz : 16 ≤ z) (hb : b ≤ z) (hv : b ≤ V) (hv' : V ≤ t)
    (hκ : 0 < κ) (hD : 0 < D)
    (hc : capacity κ (band b z)) (hr : room κ σ D (band b z) ∅)
    (f : ℕ → ℝ) (hf : ∀ p∈band z w,1 ≤ f p ∧ room κ (f p) D (band b z) {p})
    (hc' : capacity κ (band b V)) (hr' : room κ ρ D (band b V) ∅) (hρ : 1 ≤ ρ) :
    let X := (boardPlane h A).thin b.primesLE
    let Y := (switched h A z w).thin b.primesLE
    Chen.main X (band b z)*score z w σ f ≤
      (F.card:ℝ)*(2*scaleFactor t*allowance t) + 2*sq_loss t z +
      Chen.price A t * (errTotal Y (band b V) D + Chen.main Y (band b V)*(1+up ρ)) +
      3*errTotal X (band b z ∪ band z w) D := by
  let X := (boardPlane h A).thin b.primesLE
  let Y := (switched h A z w).thin b.primesLE
  have hh := main_bound X hκ hD (band_pure _ _) hc hr (band_pure _ _) (consecutive b z w) f hf
  have hh' := upper_empty Y hκ hD (band_pure _ _) hc' hr' hρ
  have hs := sw_total h (Nat.primesLE_mono hv') A z w
  rw [sw_thin h A z w hv] at hs
  have h₁ := hs.trans (mul_le_mul_of_nonneg_left hh' (price_pos ht _))
  have h₂ := square_bound (w:=w) (Combine.bounded h ht hu A) hz
  exact hh.trans (add_le_add_left ((seat_board h hx hn A hb).trans
    (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left h₂ (by norm_num)) _) h₁)) _)

lemma seat_shrink (h : Sizes t a z w v b R D E j V) (hr : Five.Range3 R)
    (l : Board t u F) (hu : t ≤ u) (hu' : u ≤ 12*t) (hg : Gap t z w v E V)
    (hn : ∀ x∈F,((seats x.1 x.2 z).card:ℝ)+1 ≤ allowance t) :
    (((boardPlane l b).thin v.primesLE).val ∅ ∅ + toler t a) *
      (localDensity (band v z)/100) ≤ (F.card:ℝ)*(2*scaleFactor t*allowance t)+25*log t*toler t a := by
  have hvz := h.hvb.trans h.hbz
  have hw := h.hwV.trans h.hV
  have ht : 16 ≤ t := by have := h.ht;omega
  have hl : 1 ≤ log t := by linarith [h.big.h₁]
  have hp : 0 < log t := by linarith
  have he : 0 ≤ toler t a := by unfold toler;positivity
  have hx := (show 0 ≤ (F.card:ℝ)*(t/(9600*(log b)^4)) by positivity).trans (normal h l hu hu')
  have hm : Weigh.medium (band v z ∪ band z w) v R := by
    have h₁ := med (v:=v) (h.hzw.trans hw)
    have h₂ := med (v:=z) hw
    constructor
    · intro x h
      exact (mem_union.mp h).elim (h₁.1 x) (h₂.1 x)
    intro p hh
    rcases mem_union.mp hh with h|h
    · exact h₁.2 p h
    exact ⟨hvz.trans_lt (h₂.2 p h).1,(h₂.2 p h).2⟩
  obtain ⟨κ,σ,ρ,f,hκ,hE,hc,hr₁,hf,hc',hr',hρ,hgap⟩ := hg.cert
  have hh := seat_switch l ht hu' h.hx hn b (h.hv.trans hvz) hvz
    (hvz.trans (h.hzw.trans h.hwV)) (h.hV.trans h.rt) hκ hE hc hr₁ f hf hc' hr' hρ
  dsimp only [Chen.main] at hh
  rw [mul_assoc _ (localDensity (band v z)),mul_assoc _ (localDensity (band v V))] at hh
  have hu₀ := add_nonneg zero_le_one (up_range hρ).1
  exact absorb hl he hx (mul_nonneg (real_density _) hu₀)
    ((mul_le_of_le_one_left hu₀ (ld_le ..)).trans (up_range hρ).2)
    (price_pos ht b) (price_top h.ht b) (score_top fun p hh => (hf p hh).1)
    hh (sw_standard_top h l hu hu' hg) hgap (squares_small h h.big)
    (costs h hr hm (Combine.bounded l ht hu' b)) (costs h hr (med h.hV) (sw_standard h l hu'))

#print axioms seat_switch
#print axioms seat_shrink
end
end Barycenter.BranchTwo


-- RichCount
namespace Barycenter.BranchTwo
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y A i : ℕ} {F : Finset PairNat}
variable {κ σ ρ : ℝ}

lemma seat_economize {L T F V : ℝ} (hl : 10^14 ≤ L) (ht : L^12 ≤ T)
    (hf : 0 ≤ F) (hv : 0 ≤ V)
    (he : F*(T/(9600*L^4)) ≤ (F*(2*(4*L)^3*(T/L^12)) + 25*L*V)*(2700*L^4)) :
    F*T ≤ L^12*V := by
  have hp : 1 ≤ L := by linarith
  have hp' : 0 < L := by linarith
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at he
  have hh : 2*(2700*L^4*(F*(2*(4*L)^3*(T/L^12)))*(9600*L^4)) ≤ F*T := by
    have h₀ : 2*2700*2*64*9600*L^11 ≤ L^12 := by
      rw [show L^12=L^11*L from pow_succ _ 11,mul_comm (L^11)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right h₀ (div_nonneg (le_trans (by positivity : 0 ≤ L^12) ht) (pow_nonneg hp'.le 12))
    rw [show L^12*(T/L^12)=T by field_simp] at h₂
    linarith only [mul_le_mul_of_nonneg_left h₂ hf]
  have h₁ : 2*(2700*L^4*(25*L*V))*(9600*L^4) ≤ L^12*V := by
    have h₀ : 2*2700*25*9600*L^9 ≤ L^12 := by
      refine le_trans ?_ (pow_le_pow_right₀ hp (by decide : (10:ℕ) ≤ 12))
      rw [show L^10=L^9*L from pow_succ _ 9,mul_comm (L^9)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right h₀ hv]
  linarith only [he,hh,h₁]

theorem seat_count (h : Sizes t a z w v b R D E j V) (hr : Five.Range3 R)
    (l : Board t u F) (hu : t ≤ u) (hu' : u ≤ 12*t) (hg : Gap t z w v E V)
    (hn : ∀ x∈F,((seats x.1 x.2 z).card:ℝ)+1 ≤ allowance t) :
    (F.card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  have hb := h.hv.trans h.hvb
  have hz := hb.trans h.hbz
  have ht := h.ht
  have hp : 0 < log t := by linarith [h.big.h₁]
  have hb₁ : 0 < log b := log_pos (by exact_mod_cast (show 1 < b by omega))
  have hz₁ : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
  have hz₂ := log_le_log (by positivity : 0 < (z:ℝ))
    (by exact_mod_cast h.hzw.trans (h.hwV.trans (h.hV.trans h.rt)) : (z:ℝ) ≤ t)
  have hb₂ := log_le_log (by positivity : 0 < (b:ℝ)) (by exact_mod_cast h.hb : (b:ℝ) ≤ t)
  have hv : 0 ≤ toler t a := by unfold toler; positivity
  have h₁ : (F.card:ℝ)*(t/(9600*(log t)^4)) ≤
      ((boardPlane l b).thin v.primesLE).val ∅ ∅ + toler t a :=
    le_trans (by gcongr) (normal h l hu hu')
  have h₂ : 1/(2700*(log t)^4) ≤ localDensity (band v z)/100 := by
    rw [le_div_iff₀ (by norm_num)]
    refine le_trans ?_ (ld_low h.hv (h.hvb.trans h.hbz))
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [pow_le_pow_left₀ hz₁.le hz₂ 4]
  have hh := (mul_le_mul h₁ h₂ (by positivity) ((by positivity : 0 ≤
      (F.card:ℝ)*(t/(9600*(log t)^4))).trans h₁)).trans (seat_shrink h hr l hu hu' hg hn)
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at hh
  have hh' := seat_economize h.big.h₁ h.big.h₄ (Nat.cast_nonneg _) hv hh
  unfold toler at hh'
  rw [pow_add,← mul_div_assoc,le_div_iff₀ (by positivity)] at hh'
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ)*(log t)^12 by positivity)
  linarith only [hh']


#print axioms seat_count
end
end Barycenter.BranchTwo


-- RichTransfer
namespace Barycenter.BranchTwo
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y A i : ℕ} {F : Finset PairNat}
variable {κ σ ρ : ℝ}

open Eight Ladder
def weakRows (t u : ℕ) := (grid t).filter fun x =>
  Triple.box t u x.1 x.2 ∧ Clean x.1 x.2 ∧ ¬rich t x.1 x.2

lemma weakRows_board (t u : ℕ) : Board t u (weakRows t u) := by
  intro x hx
  obtain ⟨_,hh,hg,_⟩ := mem_filter.mp hx
  exact ⟨hh,hg⟩

theorem weakRows_bound (hI : Five.Input3) (hs : Signal) (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 12*t →
      ((weakRows t u).card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  obtain ⟨N,hN⟩ := hs
  filter_upwards [select_sizes hI a N] with t hh u hu hu'
  obtain ⟨n,v,b,j,h,hR,hv,hvn,ht,hc⟩ := hh
  refine seat_count h hR (weakRows_board t u) hu hu' (hN n v t hv hvn ht hc) ?_
  intro x hx
  obtain ⟨_,_,_,hn⟩ := mem_filter.mp hx
  have hp : 0 < n := lt_of_lt_of_le (by have := h.hv;omega : 0 < v) hvn
  have hh : t < (n^270+1)^12 := by
    refine ((Nat.le_mul_of_pos_left _ (by decide : 0<20)).trans_lt hc).trans_le
      ((Nat.pow_le_pow_right hp (by decide : 3000 ≤ 270*12)).trans ?_)
    rw [pow_mul];exact Nat.pow_le_pow_left (Nat.le_succ _) _
  exact not_rich hh hn



def deficientRich (t : ℕ) := weakRows t (6*t) ∪ weakRows t (11*t)

theorem few_deficientRich (hI : Five.Input3) (hs : Signal) (a : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((deficientRich t).card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [weakRows_bound hI hs (a+1),he.eventually_ge_atTop 2] with t h hl
  change 2 ≤ log t at hl
  have hp : 0 < log t := by linarith
  have hu : ((deficientRich t).card:ℝ) ≤ (weakRows t (6*t)).card + ((weakRows t (11*t)).card:ℝ) :=
    by exact_mod_cast card_union_le _ _
  have h₁ := h (6*t) (by omega) (by omega)
  have h₂ := h (11*t) (by omega) (by omega)
  rw [pow_succ] at h₁ h₂
  apply le_of_mul_le_mul_right _ hp
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hu (show 0≤ (log t)^a*log t by positivity),
    mul_le_mul_of_nonneg_right hl (sq_nonneg (t:ℝ))]

theorem rich_grid :
    ∀ᶠ t : ℕ in atTop, ∀ m y : ℕ, 16*t ≤ m → m ≤ 20*t → m ≤ 2*y+12 → 2*y ≤ 3*m+12 →
      Clean m y → (m,y)∉deficientRich t → rich t m y := by
  filter_upwards [eventually_ge_atTop 16] with t ht' m y hm hm' hy hy' hg hf
  have hi : (m,y)∈grid t := mem_product.mpr
    ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  by_contra hc
  rcases le_total y m with h|h
  · have hb : Triple.box t (6*t) m y := ⟨ht',hm,hm',hy,hy',Or.inl ⟨h,rfl⟩⟩
    exact hf (mem_union_left _ (mem_filter.mpr ⟨hi,hb,hg,hc⟩))
  have hb : Triple.box t (11*t) m y := ⟨ht',hm,hm',hy,hy',Or.inr ⟨h,rfl⟩⟩
  exact hf (mem_union_right _ (mem_filter.mpr ⟨hi,hb,hg,hc⟩))

def excluded (t : ℕ) := cases14.biUnion fun a =>
  (tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficientRich t

lemma excluded_count {t : ℕ} (ht : 16 ≤ t) : (excluded t).card ≤ 14*(deficientRich t).card := by
  have h (a : ℕ × ℕ) (_ : a∈cases14) :
      ((tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficientRich t).card ≤ (deficientRich t).card := by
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
    (tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficientRich t)).trans (sum_le_sum h)
  rw [sum_const,smul_eq_mul,show cases14.card=14 by unfold cases14; simp] at hh
  exact hh

theorem few_excluded (hI : Five.Input3) (hs : Signal) (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((excluded t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [few_deficientRich hI hs (A+1),he.eventually_ge_atTop 14,
    eventually_ge_atTop 16] with t h hl ht
  change 14 ≤ log t at hl
  have hp : 0 < log t := by linarith
  have hm : ((excluded t).card:ℝ) ≤ 14*(deficientRich t).card := by exact_mod_cast excluded_count ht
  rw [pow_succ] at h
  exact (mul_le_mul_of_nonneg_right hm (pow_nonneg hp.le A)).trans
    (by linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ ((deficientRich t).card:ℝ)*(log t)^A by positivity)])


theorem rich_shifts :
    ∀ᶠ t : ℕ in atTop, ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉excluded t →
      ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
        ((2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*p+2*e+2*j-6)%3) → rich t (2*n+2*e) (4*p+2*e+2*j-6) := by
  filter_upwards [rich_grid,eventually_ge_atTop 16] with t h ht n p hn hn' hm hf e j he hj hg
  have hh := hm
  unfold Mid at hh
  have hx : (n,p) ∈ tested t := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨hn,hn'⟩,mem_range.mpr (by omega)⟩,hm⟩
  refine h _ _ (by omega) (by omega) (by omega) (by omega)
    ⟨by omega,by omega,hg⟩ ?_
  intro h₁
  exact hf (mem_biUnion.mpr ⟨(e,j),mem_product.mpr
    ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,mem_filter.mpr ⟨hx,h₁⟩⟩)

theorem rich_distance :
    ∀ᶠ t : ℕ in atTop, ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉excluded t →
      ∀ e : ℕ, e ≤ 1 → ∃ y, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*n+2*e)%3=y%3 ∧ rich t (2*n+2*e) y := by
  filter_upwards [rich_shifts,eventually_ge_atTop 16] with t h ht n p hn hn' hm hf e he
  let j := 4 - ((2*p+e+1+(2*n+2*e))%3)
  have hh := hm
  unfold Mid at hh
  have hg : (2*n+2*e)%3=(4*p+2*e+2*j-6)%3 := by unfold j; omega
  exact ⟨4*p+2*e+2*j-6,by unfold Nat.dist j; omega,hg,
    h n p hn hn' hm hf e j he (by unfold j; omega) (Or.inr hg)⟩


theorem rich_relative (hI : Five.Input3) (hs : Signal) (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((excluded t).card:ℝ)*(log t)^A ≤ (actual t).card := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [few_excluded hI hs (A+3),he.eventually_ge_atTop 256,actual_lower] with t h hl ht
  change 256 ≤ log t at hl
  have hp : 0 < log t := by linarith
  rw [pow_add] at h
  apply le_of_mul_le_mul_right _ (show 0 < 256*(log t)^2 by positivity)
  linarith [mul_le_mul_of_nonneg_right hl
    (show 0 ≤ ((excluded t).card:ℝ)*(log t)^A*(log t)^2 by positivity)]


#print axioms few_excluded
#print axioms rich_shifts
#print axioms rich_distance
#print axioms rich_relative

end
end Barycenter.BranchTwo

