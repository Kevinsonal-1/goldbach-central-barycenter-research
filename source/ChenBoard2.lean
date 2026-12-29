-- A board estimate conditional on an explicit numerical gap and the grid estimate.
-- Partial result. Compile ChenLocal and ThirdTransfer first.
import ChenLocal
import ThirdTransfer

-- ChenParameters
namespace Barycenter.Chen
open Real Finset Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y : ℕ} {F : Finset PairNat}


def Jc (a : ℕ) := (2*(B a+6)+2)*142
def Ac (a : ℕ) := 2*Jc a+a+40
structure Sizes (t a z w v b R D E j V : ℕ) : Prop where
  big : Large t
  ht : 400^4 ≤ t
  hv : 16 ≤ v
  hvb : v ≤ b
  hbz : b ≤ z
  hzw : z ≤ w
  hwV : w ≤ V
  hV : V ≤ R
  rt : R ≤ t
  lb : (log t)^(B a) ≤ (v:ℝ)
  ub : (D:ℝ) ≤ (log t)^(Jc a)
  tailb : tail v j ≤ 1/(v:ℝ)
  hd : v^142 ≤ D
  hb : b ≤ t
  hc : fits t D b
  he : v^j*E ≤ R
  hs : v^2*R^2 ≤ edgeN t
  hx : 20*t < w^3
  wide : Wide t (Ac a) b

def margin (t z w v V : ℕ) (σ ρ : ℝ) (f : ℕ → ℝ) :=
  1002/1000*fuel (region t z w) (ratio t) * (localDensity (band v V)*(1+up ρ)) +
    1/100*localDensity (band v z) ≤ localDensity (band v z)*score z w σ f

structure Gap (t z w v E V : ℕ) : Prop where
  fuel1 : fuel (region t z w) (ratio t) ≤ 1
  cert : ∃ κ σ ρ : ℝ, ∃ f : ℕ → ℝ,
    0 < κ ∧ 0 < E ∧
    capacity κ (band v z) ∧ room κ σ E (band v z) ∅ ∧
    (∀ p∈band z w,1 ≤ f p ∧ room κ (f p) E (band v z) {p}) ∧
    capacity κ (band v V) ∧ room κ ρ E (band v V) ∅ ∧ 1 ≤ ρ ∧
    margin t z w v V σ ρ f

variable (h : Sizes t a z w v b R D E j V)
lemma loss_small (h : Sizes t a z w v b R D E j V) (hl : Large t) {L : ℝ} (he : L^8 ≤ loss8 t v R) :
    L ≤ toler t a := by
  let V := log t
  have hv : 1 ≤ V := by unfold V;linarith [hl.h₁]
  have hp : 0 < V := by linarith
  have hR := h.hv.trans (h.hvb.trans (h.hbz.trans (h.hzw.trans (h.hwV.trans h.hV))))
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
      |> fun hv => div_le_div_of_nonneg_right hv (by positivity : 0 ≤ (v:ℝ))) ?_
  refine le_trans (le_of_eq ?_) (hu.trans_eq ?_)
  · unfold V; ring
  unfold toler
  rw [div_pow,← pow_mul,← pow_mul]

lemma cost_small (h : Sizes t a z w v b R D E j V) (hl : Large t) :
    priceMain t v j R ≤ toler t a := by
  have hv : 1 ≤ log t := by linarith [hl.h₁]
  have hp : 0 < log t := by linarith
  have hR := h.hv.trans (h.hvb.trans (h.hbz.trans (h.hzw.trans (h.hwV.trans h.hV))))
  have hr : 0 ≤ log R := log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))
  have hrr : log R ≤ log t := log_le_log (by positivity) (by exact_mod_cast h.rt)
  have hd := (pow_le_pow_right₀ hv (by unfold B;omega : a+12+1+4 ≤ B a)).trans h.lb
  refine le_trans ?_ (squeeze hl.h₃ (by positivity : 0 ≤ (t:ℝ)^3) hv hd)
  unfold priceMain Weigh.price edgeN
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have ht := tail_pos v j
  calc
    _ ≤ 6*(100*(t:ℝ))^3*(1*(4*log t)^2*(4*log t))*(1/(v:ℝ)) * (Real.exp 17 * log t) := by
      have := h.tailb
      gcongr
    _ = _ := by ring

lemma init_small (h : Sizes t a z w v b R D E j V) (hl : Large t) :
    (D:ℝ)^2*unitPrice t (Ac a) ≤ toler t a := by
  have hv : 1 ≤ log t := by linarith [hl.h₁]
  have hp : 0 < log t := by linarith
  have hc : 96*1024000*(100:ℝ)^2 ≤ log t := by linarith [hl.h₁]
  have hd := pow_le_pow_right₀ hv (by unfold Ac;omega : a+12+1+(Jc a*2+2) ≤ Ac a)
  refine le_trans ?_ (squeeze hc (by positivity : 0 ≤ (t:ℝ)^3) hv hd)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h.ub 2)
    (by unfold unitPrice scaleD; positivity : 0 ≤ unitPrice t (Ac a))).trans_eq ?_
  unfold unitPrice scaleD
  rw [Nat.cast_mul,Nat.cast_ofNat,pow_add (log t) (Jc a*2) 2,pow_mul]
  ring

lemma squares_small (h : Sizes t a z w v b R D E j V) (hl : Large t) :
    sq_loss t z ≤ toler t a := by
  have hv : 1 ≤ log t := by linarith [hl.h₁]
  have hc : 3*(100:ℝ)^3*64 ≤ log t := by linarith [hl.h₁]
  have hd := ((pow_le_pow_right₀ hv (by unfold B;omega : a+12+1+3 ≤ B a)).trans h.lb).trans
    (Nat.cast_le.mpr (h.hvb.trans h.hbz))
  refine le_trans (le_of_eq ?_) (squeeze hc (by positivity : 0 ≤ (t:ℝ)^3) hv hd)
  unfold sq_loss edgeN
  rw [Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma wide_small (h : Sizes t a z w v b R D E j V) (hl : Large t) :
    (D:ℝ)^2*widePrice t (Ac a) ≤ toler t a := by
  have hv : 1 ≤ log t := by linarith [hl.h₁]
  have hp : 0 < log t := by linarith
  have hc : 6*1024000*512^2*(100:ℝ)^2 ≤ log t := by linarith [hl.h₂,Real.add_one_le_exp 4352]
  have hd := pow_le_pow_right₀ hv (by unfold Ac;omega : a+12+1+(Jc a*2+6) ≤ Ac a)
  refine le_trans ?_ (squeeze hc (by positivity : 0 ≤ (t:ℝ)^3) hv hd)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h.ub 2)
    (by unfold widePrice scaleD; positivity : 0 ≤ widePrice t (Ac a))).trans_eq ?_
  unfold widePrice scaleD wideNorm
  rw [Nat.cast_mul,Nat.cast_ofNat,pow_add (log t) (Jc a*2) 6,pow_mul]
  ring


end
end Barycenter.Chen

-- ChenCosts
namespace Barycenter.Chen
open Real Finset Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y : ℕ} {F : Finset PairNat}

variable {H : ℕ}

lemma costs (h : Sizes t a z w v b R D E j V) (hr : Five.Range3 R)
    {J : Plane (edgeN t) H} {P : SetN}
    (hx : Weigh.medium P v R)
    (hb : Bound J 1 ((4*log t)^2) (4*log t)) :
    errTotal (J.thin v.primesLE) P E ≤ toler t a + toler t a := by
  have hvr := h.hvb.trans (h.hbz.trans (h.hzw.trans (h.hwV.trans h.hV)))
  have hh := h.hv.trans hvr
  refine (total_error hx h.hv hh hb E j).trans (add_le_add ?_ (cost_small h h.big))
  exact loss_small h h.big
    (Five.short_square3 hx (by have := h.hv;omega) hh hvr h.he h.hs hr hb)

lemma normal (h : Sizes t a z w v b R D E j V) (l : Board t u F)
    (hu : t ≤ u) (hu' : u ≤ 12*t) :
    (F.card:ℝ)*(t/(9600*(log b)^4)) ≤
      ((boardPlane l b).thin v.primesLE).val ∅ ∅ + toler t a := by
  have hD : 1 ≤ D := (one_le_pow₀ (by have := h.hv;omega : 1 ≤ v)).trans h.hd
  have hv : 2 ≤ v := by have := h.hv;omega
  have h₁ := (fits_info h.ht (hv.trans h.hvb) hD h.hc).1
  have hb := h.hv.trans h.hvb
  have hx : v^130 ≤ D := (Nat.pow_le_pow_right (by omega) (by decide : 130≤142)).trans h.hd
  have ht := sum_le_sum (s:=F) fun x hh =>
    true_lower (l x hh).1 (l x hh).2 hb h₁ (Nat.primesLE_mono h.hvb) hv (Subset.refl _) hx
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at ht
  rw [split_identity,union_empty]
  have hD' : D ≤ t := (Nat.le_mul_of_pos_right _ (by positivity : 0 < b^89)).trans h₁
  have he := to_ready h.wide ((Nat.pow_le_pow_right (by omega) (by decide : 88≤89)).trans
    ((Nat.le_mul_of_pos_left _ hD).trans h₁))
  exact ht.trans (add_le_add_right ((total_budget he hu hu' hD' F l.in_grid).trans
    (init_small h h.big)) _)

lemma sw_standard (h : Sizes t a z w v b R D E j V) (l : Board t u F)
    (hu' : u ≤ 12*t) :
    Bound (switched l b z w) 1 ((4*log t)^2) (4*log t) := by
  have hh := sw_bound l (by have := h.ht;omega) hu' b z w
  have hl := h.big.h₁
  exact ⟨hh.x,hh.y,by linarith,hh.ha,hh.hb,fun i hi k hk => (hh.hc i hi k hk).trans (by linarith)⟩

lemma sw_standard_top (h : Sizes t a z w v b R D E j V) (l : Board t u F)
    (hu : t ≤ u) (hu' : u ≤ 12*t) (hg : Gap t z w v E V) :
    price b t * ((switched l b z w).thin v.primesLE).val ∅ ∅ ≤
      1002/1000*fuel (region t z w) (ratio t) *
        (((boardPlane l b).thin v.primesLE).val ∅ ∅ + toler t a) +
      1001/1000*toler t a := by
  have hv : 2 ≤ v := by have := h.hv;omega
  have hh := relative_board l h.ht (by linarith [h.big.h₁]) hu hu' h.wide h.hbz h.hc
    hv h.hvb h.hd hg.fuel1
  have h₁ := fuel_pos h.ht z w
  simp only [Plane.raw,Plane.thin,measured,empty_union,union_empty] at hh ⊢
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add_right (init_small h h.big) _) (by positivity))
    (mul_le_mul_of_nonneg_left (wide_small h h.big) (by norm_num)))
end
end Barycenter.Chen

-- ChenCaps
namespace Barycenter.Chen
open Real Finset Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y : ℕ} {F : Finset PairNat}

lemma up_range {s : ℝ} (hs : 1 ≤ s) : 0 ≤ up s ∧ 1+up s ≤ 4 := by
  have hp : 0 < s := by linarith
  unfold up
  split
  next h =>
    have hk : s ≤ K := h.trans (by norm_num [K,T,d,k])
    constructor
    · rw [sub_nonneg,le_div_iff₀ hp,one_mul];exact hk
    rw [add_sub_cancel,div_le_iff₀ hp]
    norm_num [K,T,d,k]
    linarith
  next h =>
    have he := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos kp.le
      (show T-s ≤ 0 by linarith))
    have ht := tp
    have hk := kp
    constructor
    · positivity
    exact le_trans (add_le_add_right (div_le_div_of_nonneg_right he
      (by positivity : 0 ≤ k*T)) _) (by norm_num [T,d,k])

lemma ld_le (v z : ℕ) : localDensity (band v z) ≤ 1 := by
  have hp (p : ℕ) (h : p∈band v z) : 0 ≤ 1-(p:ℝ)⁻¹ := sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (by exact_mod_cast (band_pure v z p h).one_le))
  exact (prod_le_prod₀ hp (fun _ _ => sub_le_self _ (by positivity))).trans_eq prod_const_one

lemma ld_low (hv : 16 ≤ v) (hz : v ≤ z) : 1/(27*(log z)^4) ≤ localDensity (band v z) := by
  have h₁ (p : ℕ) (h : p∈band v z) : 16 < p := hv.trans_lt
    (lt_of_not_ge fun hh => (mem_sdiff.mp h).2 (Nat.mem_primesLE.mpr ⟨hh,band_pure _ _ p h⟩))
  refine (Sifting.high_density _ (hv.trans hz) (band_pure _ _) h₁
    (fun _ h => (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).1)).trans ?_
  refine prod_le_prod₀ ?_ ?_
  · intro i h
    have hh : (16:ℝ) < i := by exact_mod_cast h₁ i h
    rw [sub_nonneg,div_le_iff₀ (by linarith : (0:ℝ) < i)]
    linarith
  intro i _
  apply sub_le_sub_left
  rw [← one_div]
  gcongr
  norm_num

lemma score_top {s : ℝ} {f : ℕ → ℝ} (hf : ∀ p∈band z w,1 ≤ f p) :
    localDensity (band v z)*score z w s f ≤ 2 := by
  have hs : 0 ≤ down s := by unfold down;split <;> positivity
  have h : score z w s f ≤ 2 := by
    unfold score
    refine (sub_le_self _ (sum_nonneg fun p hp => div_nonneg
      (add_nonneg zero_le_one (up_range (hf p hp)).1) (by positivity))).trans ?_
    linarith
  exact (mul_le_mul_of_nonneg_left h (real_density _)).trans (mul_le_of_le_one_left
    (by norm_num) (ld_le ..))

lemma price_top (ht : 400^4 ≤ t) (b : ℕ) : price b t ≤ 4 * log t := by
  have hp : 0 < (t:ℝ) := by positivity
  have hl : 0 ≤ log (20*(t:ℝ)) := log_nonneg (by exact_mod_cast (show 1 ≤ 20*t by omega))
  refine (mul_le_of_le_one_left hl (density_unit b).2).trans ?_
  rw [← show ((4:ℕ):ℝ)=4 by norm_num,← Real.log_pow]
  refine log_le_log (by positivity) ?_
  exact_mod_cast (show 20*t ≤ t^4 by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((show 20≤t by omega).trans (Nat.le_self_pow (by decide) t)))
end
end Barycenter.Chen

-- ChenShrink
namespace Barycenter.Chen
open Real Finset Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y : ℕ} {F : Finset PairNat}


lemma absorb {L X Y P S U G T C X₀ Y₀ Q J : ℝ}
    (hl : 1 ≤ L) (ht : 0 ≤ T) (hx : 0 ≤ X+T) (hu : 0 ≤ U)
    (hu' : U ≤ 4) (hc : 0 ≤ C) (hc' : C ≤ 4*L) (hs : S ≤ 2)
    (h₀ : X*S ≤ J + 2*Q + C*(Y₀ + Y*U) + 3*X₀)
    (h₁ : C*Y ≤ G*(X+T) + 1001/1000*T)
    (h₂ : G*U + 1/100*P ≤ S)
    (h₃ : Q ≤ T) (h₄ : X₀ ≤ T+T) (h₅ : Y₀ ≤ T+T) :
    (X+T)*(P/100) ≤ J + 25*L*T := by
  linarith only [h₀,mul_le_mul_of_nonneg_left h₂ hx,mul_le_mul_of_nonneg_right hs ht,
    mul_le_mul_of_nonneg_right h₁ hu,mul_le_mul_of_nonneg_right hu' ht,
    mul_le_mul_of_nonneg_left h₅ hc,mul_le_mul_of_nonneg_right hc' ht,h₄,h₃,
    le_mul_of_one_le_left ht hl,ht]

lemma med (hw : w ≤ R) : Weigh.medium (band v w) v R := by
  refine ⟨band_pure _ _,fun p hp => ⟨?_,(Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).1.trans hw⟩⟩
  exact lt_of_not_ge fun h => (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨h,band_pure _ _ p hp⟩)

lemma shrink (h : Sizes t a z w v b R D E j V) (hr : Five.Range3 R)
    (l : Board t u F) (hu : t ≤ u) (hu' : u ≤ 12*t) (hg : Gap t z w v E V)
    (hn : ∀ x∈F,¬Pass2 x.1 x.2 z) :
    (((boardPlane l b).thin v.primesLE).val ∅ ∅ + toler t a) *
      (localDensity (band v z)/100) ≤ (F.card:ℝ)*(2*scaleFactor t)+25*log t*toler t a := by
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
  have hh := switch_bound l ht hu' h.hx hn b (h.hv.trans hvz) hvz
    (hvz.trans (h.hzw.trans h.hwV)) (h.hV.trans h.rt) hκ hE hc hr₁ f hf hc' hr' hρ
  dsimp only [main] at hh
  rw [mul_assoc _ (localDensity (band v z)),mul_assoc _ (localDensity (band v V))] at hh
  have hu₀ := add_nonneg zero_le_one (up_range hρ).1
  exact absorb hl he hx (mul_nonneg (real_density _) hu₀)
    ((mul_le_of_le_one_left hu₀ (ld_le ..)).trans (up_range hρ).2)
    (price_pos ht b) (price_top h.ht b) (score_top fun p hh => (hf p hh).1)
    hh (sw_standard_top h l hu hu' hg) hgap (squares_small h h.big)
    (costs h hr hm (Combine.bounded l ht hu' b)) (costs h hr (med h.hV) (sw_standard h l hu'))
end
end Barycenter.Chen

-- ChenEconomy
namespace Barycenter.Chen
open Real Finset Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y : ℕ} {F : Finset PairNat}


lemma economize {L T F V : ℝ} (hl : 10^14 ≤ L) (ht : L^12 ≤ T)
    (hf : 0 ≤ F) (hv : 0 ≤ V)
    (he : F*(T/(9600*L^4)) ≤ (F*(2*(4*L)^3) + 25*L*V)*(2700*L^4)) :
    F*T ≤ L^12*V := by
  have hp : 1 ≤ L := by linarith
  have hp' : 0 < L := by linarith
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at he
  have hh : 2*(2700*L^4*(F*(2*(4*L)^3))*(9600*L^4)) ≤ F*T := by
    have h₀ : 2*2700*2*64*9600*L^11 ≤ T := by
      refine le_trans ?_ ht
      rw [show L^12=L^11*L from pow_succ _ 11,mul_comm (L^11)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h₀ hf]
  have h₁ : 2*(2700*L^4*(25*L*V))*(9600*L^4) ≤ L^12*V := by
    have h₀ : 2*2700*25*9600*L^9 ≤ L^12 := by
      refine le_trans ?_ (pow_le_pow_right₀ hp (by decide : (10:ℕ) ≤ 12))
      rw [show L^10=L^9*L from pow_succ _ 9,mul_comm (L^9)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right h₀ hv]
  linarith only [he,hh,h₁]

theorem board2 (h : Sizes t a z w v b R D E j V) (hr : Five.Range3 R)
    (l : Board t u F) (hu : t ≤ u) (hu' : u ≤ 12*t) (hg : Gap t z w v E V)
    (hn : ∀ x∈F,¬Pass2 x.1 x.2 z) :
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
      (F.card:ℝ)*(t/(9600*(log t)^4))).trans h₁)).trans (shrink h hr l hu hu' hg hn)
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at hh
  have hh' := economize h.big.h₁ h.big.h₄ (Nat.cast_nonneg _) hv hh
  unfold toler at hh'
  rw [pow_add,← mul_div_assoc,le_div_iff₀ (by positivity)] at hh'
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ)*(log t)^12 by positivity)
  linarith only [hh']

end
end Barycenter.Chen
#print axioms Barycenter.Chen.loss_small
#print axioms Barycenter.Chen.normal
#print axioms Barycenter.Chen.sw_standard_top
#print axioms Barycenter.Chen.shrink
#print axioms Barycenter.Chen.board2
