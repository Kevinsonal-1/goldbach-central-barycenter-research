-- Arbitrarily large fixed square-root advantages for every prescribed binary target.
-- Partial result for L-goldbach-gn11-central-barycenter. See ADVANTAGE.md.
-- Depends on the companion Pad and its recursively checked prerequisites.
import Pad

-- advPower
namespace Barycenter.Advantage
open Finset Real Filter Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {t i j k b c d p e g r : ℕ} {D : SetN} {M : Mask} {E σ τ : Bits}
  {X : Finset ℕ}


lemma double_step (m : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : 0 ≤ 2*(u+v-1) + m*u^2) :
    2 ≤ (1+u)^(2*m) + v^(2*m) := by
  have h₁ := one_add_mul_le_pow (by linarith only [hu] : -2 ≤ u) m
  have h₂ := one_add_mul_le_pow (by linarith only [hv] : -2 ≤ v-1) (2*m)
  rw [show 1+(v-1)=v by ring,Nat.cast_mul,Nat.cast_ofNat] at h₂
  have h₃ := pow_le_pow_left₀ (show 0 ≤ 1+(m:ℝ)*u by positivity) h₁ 2
  rw [← pow_mul,mul_comm m 2] at h₃
  linarith only [h₂,h₃,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) h]

lemma power_step (m : ℕ) {A x y : ℝ} (ha : 0<A) (hx : A ≤ x^2) (hy : 0 ≤ y)
    (hu : y ≤ x) (hm : 4*y ≤ m) :
    2*A^(2*m) ≤ (max 0 (A+2*x-y))^(2*m) + (max 0 (A-2*x-y))^(2*m) := by
  let u := (2*x-y)/A
  let v := max 0 (A-2*x-y)/A
  have hu' : 0 ≤ u := div_nonneg (by linarith only [hy,hu]) ha.le
  have hv' : 0 ≤ v := div_nonneg (le_max_left _ _) ha.le
  have hs : 0 ≤ 2*(u+v-1)+m*u^2 := by
    have hh := le_max_right 0 (A-2*x-y)
    have h₀ : A ≤ (2*x-y)^2 := hx.trans (pow_le_pow_left₀
      (hy.trans hu) (by linarith only [hu]) 2)
    have h₁ := mul_le_mul hm h₀ ha.le (Nat.cast_nonneg m)
    have h₂ := mul_le_mul_of_nonneg_left hh ha.le
    unfold u v
    field_simp
    linarith only [h₁,h₂]
  have ht : 1+u=max 0 (A+2*x-y)/A := by
    rw [max_eq_right (by linarith only [ha,hu,hy] : 0 ≤ A+2*x-y)]
    unfold u
    field_simp
    ring
  have hh := double_step m hu' hv' hs
  unfold v at hh
  rw [ht,div_pow,div_pow,← add_div,le_div_iff₀ (by positivity)] at hh
  exact hh

#print axioms power_step
end
end Barycenter.Advantage

-- advPair
namespace Barycenter.Advantage
open Finset Real Filter Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {t i j k b c d p e g r : ℕ} {D : SetN} {M : Mask} {E σ τ : Bits}
  {X : Finset ℕ}


def balance (c g r : ℕ) : ℝ := 2*(r:ℝ) + 2*c - g
def cushion (c g r : ℕ) : ℝ := (balance c g r)^2 - c*g
def reserve (c g r : ℕ) : ℝ := (max 0 (cushion c g r))^(2*(4*c))

lemma balance_hit (c g r : ℕ) : balance c (g+1) (r+1) = balance c g r + 1 := by
  unfold balance
  push_cast
  ring

lemma balance_miss (c g r : ℕ) : balance c (g+1) r = balance c g r - 1 := by
  unfold balance
  push_cast
  ring

lemma large_balance (hp : 0 < cushion c g r)
    (hx : 0 ≤ balance c g r) : (c:ℝ) ≤ balance c g r := by
  rcases le_total g c with hg|hg
  · have h : (g:ℝ) ≤ c := Nat.cast_le.mpr hg
    unfold balance
    linarith only [h,Nat.cast_nonneg (α:=ℝ) r]
  have h := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hg) (Nat.cast_nonneg (α:=ℝ) c)
  unfold cushion at hp
  by_contra! hlt
  have h₁ := pow_le_pow_left₀ hx hlt.le 2
  linarith only [hp,h,h₁]

lemma reserve_step (hc : 1 ≤ c) (hp : 0 < cushion c g r)
    (hx : 0 ≤ balance c g r) :
    2 * reserve c g r ≤ reserve c (g+1) (r+1) + reserve c (g+1) r := by
  have hp₁ : cushion c (g+1) (r+1) = cushion c g r + 2*balance c g r - (c-1:ℝ) := by
    unfold cushion
    rw [balance_hit]
    push_cast
    ring
  have hp₂ : cushion c (g+1) r = cushion c g r - 2*balance c g r - (c-1:ℝ) := by
    unfold cushion
    rw [balance_miss]
    push_cast
    ring
  have h₁ : cushion c g r ≤ (balance c g r)^2 := sub_le_self _ (by positivity)
  have h₂ : (1:ℝ) ≤ c := by exact_mod_cast hc
  have h₃ : (c-1:ℝ) ≤ balance c g r := by linarith only [large_balance hp hx]
  unfold reserve
  rw [max_eq_right hp.le,hp₁,hp₂]
  exact power_step _ hp h₁ (sub_nonneg.mpr h₂) h₃
    (by push_cast;linarith)

lemma reserve_pos (hc : 1 ≤ c) (hp : 0 < reserve c g r) : 0 < cushion c g r := by
  by_contra! hh
  unfold reserve at hp
  rw [max_eq_left hh,zero_pow (by omega : 2*(4*c) ≠ 0)] at hp
  exact lt_irrefl _ hp

lemma reserve_init (hc : 1 ≤ c) : 1 ≤ reserve c 0 0 := by
  apply one_le_pow₀
  apply le_max_of_le_right
  have h : (1:ℝ) ≤ c := by exact_mod_cast hc
  unfold cushion balance
  simp only [Nat.cast_zero,mul_zero,sub_zero,zero_add]
  exact one_le_pow₀ (by linarith only [h])

lemma reserve_more (hp : 0 < cushion c g r)
    (hx : 0 ≤ balance c g r) :
    reserve c g r ≤ reserve c (g+1) (r+1) := by
  apply pow_le_pow_left₀ (le_max_left _ _)
  apply max_le (le_max_left _ _)
  apply le_max_of_le_right
  have h := large_balance hp hx
  unfold cushion
  rw [balance_hit]
  push_cast
  linarith only [h,hx]

#print axioms reserve_step
#print axioms reserve_pos
end
end Barycenter.Advantage
namespace Barycenter.Advantage
open Finset Real Filter Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {t i j k b c d p e g r : ℕ} {D : SetN} {M : Mask} {E σ τ : Bits}
  {X : Finset ℕ}

variable {h : ℕ}

def cap (h c k r : ℕ) : ℝ := 2^(min h k)*reserve c k r
def within (D : SetN) (b h c t i k r : ℕ) :=
  ∀ d : ℕ, potential D b t i d < cap h c k r

lemma within_start (hc : 1 ≤ c) (hi : i∈block t) (hv : i∉fence D b t) :
    within D b h c t i 0 0 := by
  intro d
  have hx := light_start hi hv d
  rw [load,sum_singleton,card_singleton,Nat.cast_one] at hx
  rw [cap,min_eq_right (Nat.zero_le _),pow_zero,one_mul]
  linarith only [hx,reserve_init hc]

lemma within_reserve (hh : within D b h c t i k r) : 0 < reserve c k r := by
  by_contra! hs
  have hp := hh 0
  rw [potential,cap] at hp
  exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs)

lemma within_sum (he : e ≤ 1) (hh : within D b h c t i k r) (d : ℕ) :
    potential D b (2*t) (2*i+e) d + potential D b (2*t) (2*i+(1-e)) d <
      2*cap h c k r := by
  have hp := hh (d+1)
  rw [potential] at hp
  have hs : 0 ≤ charge D b t i := by unfold charge;split <;> positivity
  rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
  · simp only [Nat.sub_zero,add_zero]
    linarith only [hp,hs]
  simp only [Nat.sub_self,add_zero]
  linarith only [hp,hs]

lemma within_prefix (he : e ≤ 1) (hc : 1 ≤ c) (hk : k<h)
    (hh : within D b h c t i k r) (hx : 0 ≤ balance c k r) :
    within D b h c (2*t) (2*i+e) (k+1) (r+1) := by
  intro d
  have hp := within_sum he hh d
  have ha := potential_nonneg D b (2*t) (2*i+(1-e)) d
  have hu := mul_le_mul_of_nonneg_left (reserve_more (reserve_pos hc (within_reserve hh)) hx)
    (show 0 ≤ (2:ℝ)^(k+1) by positivity)
  rw [cap,min_eq_right hk.le] at hp
  rw [cap,min_eq_right hk]
  rw [pow_succ] at hu ⊢
  linarith only [hp,ha,hu]

lemma within_choice (he : e ≤ 1) (hc : 1 ≤ c) (hk : h≤k)
    (hh : within D b h c t i k r) (hx : 0 ≤ balance c k r) :
    within D b h c (2*t) (2*i+e) (k+1) (r+1) ∨
    within D b h c (2*t) (2*i+(1-e)) (k+1) r := by
  by_contra hn
  unfold within at hn
  push Not at hn
  obtain ⟨⟨d,hd⟩,⟨w,hw⟩⟩ := hn
  have hp := within_sum he hh (max d w)
  have hu := mul_le_mul_of_nonneg_left (reserve_step hc (reserve_pos hc (within_reserve hh)) hx)
    (show 0 ≤ (2:ℝ)^h by positivity)
  rw [cap,min_eq_left hk] at hp
  rw [cap,min_eq_left (by omega : h ≤ k+1)] at hd hw
  linarith only [hp,hu,hd,hw,potential_mono D b (2*t) (2*i+e) (le_max_left d w),
    potential_mono D b (2*t) (2*i+(1-e)) (le_max_right d w)]

#print axioms within_start
#print axioms within_prefix
#print axioms within_choice
end
end Barycenter.Advantage

-- advRoute
namespace Barycenter.Advantage
open Finset Real Filter Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {t i j k b c d p e g r : ℕ} {D : SetN} {M : Mask} {E σ τ : Bits}
  {X : Finset ℕ}

variable {h : ℕ}

def bit (D : SetN) (b h c t i k r e : ℕ) :=
  if within D b h c (2*t) (2*i+e) (k+1) (r+1) then e else 1-e

lemma bit_ok (he : e ≤ 1) (D : SetN) (b h c t i k r : ℕ) :
    bit D b h c t i k r e ≤ 1 := by unfold bit;split <;> omega

lemma advance (he : e ≤ 1) (hc : 1 ≤ c)
    (hh : within D b h c t i k r) (hx : 0 ≤ balance c k r) :
    let y := bit D b h c t i k r e
    let z := r + if y=e then 1 else 0
    (k < h → y=e) ∧ within D b h c (2*t) (2*i+y) (k+1) z ∧
      0 ≤ balance c (k+1) z := by
  dsimp only [bit]
  split
  next hhit =>
    rw [ite_eq_left rfl,balance_hit]
    exact ⟨fun _ => rfl,hhit,by linarith only [hx]⟩
  next hmiss =>
    have hk : h ≤ k := le_of_not_gt fun hu => hmiss (within_prefix he hc hu hh hx)
    have hm := (within_choice he hc hk hh hx).resolve_left hmiss
    rw [ite_eq_right (by omega : 1-e ≠ e),add_zero,balance_miss]
    have hu := large_balance (reserve_pos hc (within_reserve hh)) hx
    have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
    exact ⟨by omega,hm,by linarith only [hu,hc']⟩

def position (D : SetN) (E : Bits) (b h c t i : ℕ) : ℕ → ℕ × ℕ
  | 0 => (i,0)
  | k+1 =>
    let z := position D E b h c t i k
    let y := bit D b h c (scale t k) z.1 k z.2 (E k)
    (2*z.1+y,z.2 + if y=E k then 1 else 0)

def follow (D : SetN) (E : Bits) (b h c t i k : ℕ) :=
  let z := position D E b h c t i k
  bit D b h c (scale t k) z.1 k z.2 (E k)

def matchCount (E σ : Bits) (k : ℕ) :=
  ((range k).filter fun u => σ u=E u).card

lemma matchCount_next (E σ : Bits) (k : ℕ) :
    matchCount E σ (k+1) = matchCount E σ k + if σ k=E k then 1 else 0 := by
  rw [matchCount,matchCount,range_add_one,filter_insert]
  split <;> simp

lemma position_eq (D : SetN) (E : Bits) (b h c t i k : ℕ) :
    let σ := follow D E b h c t i
    position D E b h c t i k = (branch i σ k,matchCount E σ k) := by
  let σ := follow D E b h c t i
  induction k with
  | zero => simp [position,branch,matchCount]
  | succ k ih =>
    change position D E b h c t i k = (branch i σ k,matchCount E σ k) at ih
    change position D E b h c t i (k+1) = (branch i σ (k+1),matchCount E σ (k+1))
    have h₁ : (position D E b h c t i k).1 = branch i σ k := congrArg Prod.fst ih
    have h₂ : (position D E b h c t i k).2 = matchCount E σ k := congrArg Prod.snd ih
    rw [position,branch,matchCount_next,← h₁,← h₂]
    rfl

lemma progress (hi : i∈block t) (hv : i∉fence D b t) (hc : 1 ≤ c)
    (he : binary E) (h k : ℕ) :
    let z := position D E b h c t i k
    within D b h c (scale t k) z.1 k z.2 ∧ 0 ≤ balance c k z.2 := by
  induction k with
  | zero =>
    simp only [position,scale,pow_zero,one_mul]
    exact ⟨within_start hc hi hv,by simp [balance]⟩
  | succ k ih =>
    rw [scale_succ,position]
    exact (advance (he k) hc ih.1 ih.2).2

lemma identical (hi : i∈block t) (hv : i∉fence D b t) (hc : 1 ≤ c)
    (he : binary E) (hk : k<h) : follow D E b h c t i k = E k := by
  have hh := progress hi hv hc he h k
  exact (advance (he k) hc hh.1 hh.2).1 hk

#print axioms progress
#print axioms identical
end
end Barycenter.Advantage
namespace Barycenter.Advantage
open Finset Real Filter Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {t i j k b c d p e g r : ℕ} {D : SetN} {M : Mask} {E σ τ : Bits}
  {X : Finset ℕ}

variable {h a : ℕ}

lemma cap_bound (ht : 1 ≤ t) (hl : 4 ≤ log t) (hz : 2*(c:ℝ) ≤ log t)
    (hb : (2:ℝ)^h ≤ (log t)^a) (hr : r ≤ k) (hx : 0 ≤ balance c k r) :
    cap h c k r ≤ (log (scale t k))^(a+32*c) := by
  let L := log (scale t k)
  have h₁ : 4+k/2 ≤ L := scale_log hl k
  have h₂ : log t ≤ L := log_le_log (by positivity)
    (Nat.cast_le.mpr (show t ≤ scale t k from Nat.le_mul_of_pos_left _ (by positivity)))
  have h₃ : 3 ≤ L := by linarith only [hl,h₂]
  have h₄ : 0 ≤ L := by linarith only [h₃]
  have h₅ : balance c k r ≤ L^2 := by
    unfold balance
    have hw := mul_le_mul_of_nonneg_right h₃ h₄
    linarith only [h₁,h₂,hz,hw,(show (r:ℝ) ≤ k from Nat.cast_le.mpr hr)]
  have ha : max 0 (cushion c k r) ≤ L^4 := by
    apply max_le (by positivity)
    unfold cushion
    have hh := pow_le_pow_left₀ hx h₅ 2
    rw [← pow_mul] at hh
    exact (sub_le_self _ (by positivity)).trans hh
  have hu := pow_le_pow_left₀ (le_max_left _ _) ha (2*(4*c))
  rw [← pow_mul,show 4*(2*(4*c)) = 32*c by omega] at hu
  have hv : (2:ℝ)^(min h k) ≤ L^a :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (min_le_left h k)).trans
      (hb.trans (pow_le_pow_left₀ (log_natCast_nonneg _) h₂ a))
  rw [pow_add]
  exact mul_le_mul hv hu (pow_nonneg (le_max_left _ _) _) (pow_nonneg h₄ _)

lemma safe (ht : 1 ≤ t) (hl : 4 ≤ log t) (hz : 2*(c:ℝ) ≤ log t)
    (hb : (2:ℝ)^h ≤ (log t)^a)
    (hi : i∈block t) (hv : i∉fence D (a+32*c) t) (hc : 1 ≤ c) (he : binary E) :
    Shadow.clear D t i (follow D E (a+32*c) h c t i) := by
  let σ := follow D E (a+32*c) h c t i
  intro k
  have hs := progress hi hv hc he h k
  rw [position_eq] at hs
  have hp : matchCount E σ k ≤ k :=
    (card_filter_le _ _).trans_eq (card_range k)
  have hh := cap_bound ht hl hz hb hp hs.2
  have hu := hs.1 1
  intro hm
  have hw : potential D (a+32*c) (scale t k) (branch i σ k) 1 =
      (log (scale t k))^(a+32*c) := by
    change branch i σ k ∈ D (scale t k) at hm
    simp [potential,charge,hm]
  exact hu.not_ge (hh.trans_eq hw.symm)

#print axioms cap_bound
#print axioms safe
end
end Barycenter.Advantage

-- advWin
namespace Barycenter.Advantage
open Finset Real Filter Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {t i j k b c d p e g r : ℕ} {D : SetN} {M : Mask} {E σ τ : Bits}
  {X : Finset ℕ}

variable {h : ℕ}

lemma coefficient (hk : 64*c ≤ k) (hx : 0 ≤ balance (4*c) k r)
    (hp : 0 < cushion (4*c) k r) :
    (k:ℝ) + Real.sqrt ((c:ℝ)*k) < 2*r := by
  have hk' : 64*(c:ℝ) ≤ k := by exact_mod_cast hk
  have he := sq_sqrt (show 0 ≤ (c:ℝ)*k by positivity)
  have hs := sqrt_nonneg ((c:ℝ)*k)
  have ha : 8*(c:ℝ) ≤ Real.sqrt ((c:ℝ)*k) := by
    by_contra! hh
    have h₁ := mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg (α:=ℝ) c)
    have h₂ := pow_lt_pow_left₀ hh hs (by decide : (2:ℕ) ≠ 0)
    linarith only [he,h₁,h₂]
  have hw : 2*Real.sqrt ((c:ℝ)*k) < balance (4*c) k r := by
    by_contra! hh
    have hu := pow_le_pow_left₀ hx hh 2
    unfold cushion at hp
    rw [Nat.cast_mul,Nat.cast_ofNat] at hp
    linarith only [he,hp,hu]
  unfold balance at hw
  push_cast at hw
  linarith only [hw,ha]

def dominates (c h : ℕ) (E σ : Bits) :=
  (∀ k<h, σ k = E k) ∧ ∀ k≥c,
    (k:ℝ)+Real.sqrt ((c:ℝ)*k) ≤ 2*(matchCount E σ k:ℝ)

theorem victory (hi : i∈block t) (hv : i∉fence D b t) (hc : 1 ≤ c)
    (hh : 64*c ≤ h) (he : binary E) :
    dominates c h E (follow D E b h (4*c) t i) := by
  have hc' : 1 ≤ 4*c := by omega
  have hm := fun k (hk : k<h) => identical hi hv hc' he hk
  refine ⟨hm,?_⟩
  intro k hk
  by_cases hu : k < h
  · have heq : matchCount E (follow D E b h (4*c) t i) k = k := by
      rw [matchCount,filter_eq_self.mpr (fun j hj => hm j ((mem_range.mp hj).trans hu)),card_range]
    rw [heq]
    have hp := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (Nat.cast_nonneg (α:=ℝ) k)
    have hs := sqrt_le_iff.mpr ⟨Nat.cast_nonneg (α:=ℝ) k,
      show (c:ℝ)*k ≤ (k:ℝ)^2 by rw [sq];exact hp⟩
    linarith only [hs]
  have hs := progress hi hv hc' he h k
  rw [position_eq] at hs
  exact (coefficient (by omega : 64*c ≤ k) hs.2
    (reserve_pos hc' (within_reserve hs.1))).le

#print axioms coefficient
#print axioms victory
end
end Barycenter.Advantage

-- advFinal
namespace Barycenter.Advantage
open Finset Real Filter Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {t i j k b c d p e g r : ℕ} {D : SetN} {M : Mask} {E σ τ : Bits}
  {X : Finset ℕ}

variable {h : ℕ}

def wins (b c d r t i : ℕ) :=
  ∀ h, (2:ℝ)^h ≤ (log t)^b → ∀ E : Bits, binary E →
  ∃ σ : Bits, binary σ ∧ dominates c h E σ ∧
    ∀ τ : Bits, binary τ → changes t d r σ τ →
      ∀ j : ℕ, (Nat.dist i j:ℝ) ≤ (log t)^d →
        secure d t j τ ∧ strongZone d t j τ

def price (b c : ℕ) := b+1+32*(4*c)

lemma enlarged (hl : 4 ≤ log t) (hn : (2:ℝ)^(64*c) ≤ log t)
    (hh : (2:ℝ)^h ≤ (log t)^b) :
    (2:ℝ)^(max h (64*c)) ≤ (log t)^(b+1) := by
  have hp : 1 ≤ log t := by linarith only [hl]
  rcases le_total h (64*c) with hc|hc
  · rw [max_eq_right hc]
    exact hn.trans (by simpa only [pow_one] using
      pow_le_pow_right₀ hp (show 1 ≤ b+1 by omega))
  rw [max_eq_left hc]
  exact hh.trans (pow_le_pow_right₀ hp (Nat.le_succ _))

theorem wins_of (hc : 1 ≤ c) (ht : 1 ≤ t) (hl : 4 ≤ log t)
    (hz : 2*((4*c:ℕ):ℝ) ≤ log t) (hn : (2:ℝ)^(64*c) ≤ log t)
    (hr : ∀ s≥t, ready s) (hi : i∈block t)
    (hv : i∉avoid (price b c) d r t) : wins b c d r t i := by
  let D := layers d guarded (r+2)
  have hv' : i∉D t := light_safe (light_start hi hv)
    (by rw [card_singleton,Nat.cast_one];exact one_le_pow₀ (by linarith only [hl]))
    (mem_singleton_self _)
  intro h hh E he
  let u := max h (64*c)
  let σ := follow D E (price b c) u (4*c) t i
  have hx : binary σ := fun k => bit_ok (he k) ..
  have hf : dominates c u E σ := victory hi hv hc (le_max_right h (64*c)) he
  have hb : (2:ℝ)^u ≤ (log t)^(b+1) := enlarged hl hn hh
  have h₁ : Shadow.clear D t i σ := safe ht hl hz hb hi hv (by omega) he
  refine ⟨σ,hx,⟨fun k hk => hf.1 k (hk.trans_le (le_max_left _ _)),hf.2⟩,?_⟩
  intro τ hτ hd j hj
  have h₂ : Shadow.clear (layers d guarded (r+1)) t j σ := relocate ht hl hj h₁
  have h₃ := patches_safe ht hl hx hd h₂
  obtain ⟨h₄,_⟩ := quiet ht hl hi (skip_extra (d:=r+1) hv') hj
  have hh' := zone_of ht hl h₄ hτ h₃
  have hh'' := zone_healthy hr hτ hh'
  exact ⟨⟨hh',hh'',fun _ hp => walk_track hh'' hp⟩,region hr hh'⟩

theorem advantage (a b c d r : ℕ) (hc : 1 ≤ c) :
    ∀ᶠ t : ℕ in atTop, ((avoid (price b c) d r t).card:ℝ)*(log t)^a ≤ t ∧
      ∀ i∈block t, i∉avoid (price b c) d r t → wins b c d r t i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp prepared
  filter_upwards [avoid_small (price b c) d r a,eventually_ge_atTop (N+1),log_event 4,
    log_event (2*((4*c:ℕ):ℝ)),log_event ((2:ℝ)^(64*c))] with t he ht hl hz hn
  rw [pow_one] at he
  exact ⟨he,fun _ hi hv =>
    wins_of hc (by omega) hl hz hn (fun s hs => hN s (by omega)) hi hv⟩

theorem near (a b c d r : ℕ) (hc : 1 ≤ c) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∃ i∈block (n/8), (Nat.dist n (2*i):ℝ)*(log n)^a ≤ n ∧ wins b c d r (n/8) i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((sparse_near (avoid_small (price b c) d r) a).and (advantage a b c d r hc))
  filter_upwards [eventually_ge_atTop (8*N+64)] with n ht he
  rw [Nat.even_iff] at he
  have hi : n/2 ∈ block (n/8) := mem_Ico.mpr ⟨by omega,by omega⟩
  have hn := hN (n/8) (by omega)
  obtain ⟨j,hj,hv,hd⟩ := hn.1 _ hi
  rw [show 2*(n/2) = n by omega] at hd
  exact ⟨j,hj,hd,hn.2.2 j hj hv⟩

#print axioms wins_of
#print axioms advantage
#print axioms near
end
end Barycenter.Advantage

-- advUnbounded
namespace Barycenter.Advantage
open Finset Real Filter Barycenter.P2Rows Barycenter.Shadow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {t i j k b c d p e g r : ℕ} {D : SetN} {M : Mask} {E σ τ : Bits}
  {X : Finset ℕ}


def available (t r : ℕ) :=
  1 ≤ r ∧ ((avoid (price r r) r r t).card:ℝ)*(log t)^r ≤ t ∧
    (∀ i∈block t, i∉avoid (price r r) r r t → wins r r r r t i) ∧
    ∀ i∈block t, ∃ j∈block t,
      (Nat.dist (2*i) (2*j):ℝ)*(log ((2*i:ℕ):ℝ))^r ≤ (2*i:ℕ) ∧ wins r r r r t j

lemma available_event (hr : 1 ≤ r) : ∀ᶠ t : ℕ in atTop, available t r := by
  filter_upwards [advantage r r r r r hr,
    sparse_near (avoid_small (price r r) r r) r] with t h hn
  refine ⟨hr,h.1,h.2,fun i hi => ?_⟩
  obtain ⟨j,hj,hv,hd⟩ := hn i hi
  exact ⟨j,hj,hd,h.2 j hj hv⟩

def enduring (t r : ℕ) := ∀ s ≥ t, available s r
def growth (t : ℕ) := Nat.findGreatest (enduring t) t

theorem growth_mono : Monotone growth := by
  intro t s hs
  exact Nat.findGreatest_mono (fun _ h u hu => h u (hs.trans hu)) hs

lemma growth_large (r : ℕ) : ∀ᶠ t : ℕ in atTop, r ≤ growth t := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (available_event (Nat.succ_pos r))
  filter_upwards [eventually_ge_atTop (N+r+1)] with t ht
  exact (Nat.le_succ r).trans (Nat.le_findGreatest (by omega) (fun s hs => hN s (by omega)))

theorem growth_unbounded : Tendsto growth atTop atTop :=
  tendsto_atTop.2 growth_large

theorem unbounded : ∀ᶠ t : ℕ in atTop, available t (growth t) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (available_event (le_refl 1))
  filter_upwards [eventually_ge_atTop (N+1)] with t ht
  have hh : enduring t 1 := fun s hs => hN s (by omega)
  have hu : enduring t (growth t) := Nat.findGreatest_spec (by omega : 1 ≤ t) hh
  exact hu t le_rfl

def depth (t : ℕ) := Nat.log 2 ⌊(log t)^(growth t)⌋₊

lemma depth_upper (hl : 4 ≤ log t) : (2:ℝ)^(depth t) ≤ (log t)^(growth t) := by
  have h : (1:ℝ) ≤ (log t)^(growth t) := one_le_pow₀ (by linarith only [hl])
  have hp : 1 ≤ ⌊(log t)^(growth t)⌋₊ :=
    Nat.le_floor (by simpa only [Nat.cast_one] using h)
  refine le_trans ?_ (Nat.floor_le (show 0 ≤ (log t)^(growth t) by positivity))
  unfold depth
  exact_mod_cast (Nat.pow_log_le_self 2 (by omega : ⌊(log t)^(growth t)⌋₊ ≠ 0))

theorem depth_large (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, (log t)^a < (2:ℝ)^(depth t) := by
  filter_upwards [growth_large (a+1),log_event 4] with t hg hl
  have hp : 1 ≤ log t := by linarith only [hl]
  have hx : (log t)^a*log t ≤ (log t)^(growth t) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hp hg
  have hh : (log t)^(growth t) < (2:ℝ)^(depth t+1) := by
    let U := ⌊(log t)^(growth t)⌋₊
    have hu : U+1 ≤ 2^(Nat.log 2 U+1) :=
      Nat.lt_pow_succ_log_self (by decide : 1<2) U
    have hu' : (U:ℝ)+1 ≤ (2:ℝ)^(depth t+1) := by unfold depth;exact_mod_cast hu
    exact (Nat.lt_floor_add_one _).trans_le hu'
  rw [pow_succ] at hh
  linarith only [hh,hx,mul_le_mul_of_nonneg_left hl (pow_nonneg (log_natCast_nonneg t) a),
    pow_nonneg (log_natCast_nonneg t) a]

theorem consecutive :
    ∀ᶠ n : ℕ in atTop, Even n →
      let t := n/8
      let u := growth t
      ∃ i∈block t, (Nat.dist n (2*i):ℝ)*(log n)^u ≤ n ∧
        ∀ E : Bits, binary E → ∃ σ : Bits, binary σ ∧ dominates u (depth t) E σ ∧
        ∀ j : ℕ, (Nat.dist i j:ℝ) ≤ (2:ℝ)^(depth t) →
          secure u t j σ ∧ strongZone u t j σ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (unbounded.and (log_event 4))
  filter_upwards [eventually_ge_atTop (8*N+64)] with n hn he
  rw [Nat.even_iff] at he
  have hi : n/2 ∈ block (n/8) := mem_Ico.mpr ⟨by omega,by omega⟩
  obtain ⟨ha,hl⟩ := hN (n/8) (by omega)
  obtain ⟨i,hi',hd,hw⟩ := ha.2.2.2 _ hi
  rw [show 2*(n/2)=n by omega] at hd
  refine ⟨i,hi',hd,fun E hE => ?_⟩
  obtain ⟨σ,hσ,hg,hg'⟩ := hw _ (depth_upper hl) _ hE
  exact ⟨σ,hσ,hg,fun j hj => hg' σ hσ (changes.same _ _) j (hj.trans (depth_upper hl))⟩

#print axioms consecutive
#print axioms growth_mono
#print axioms growth_unbounded
#print axioms unbounded
#print axioms depth_upper
#print axioms depth_large
end
end Barycenter.Advantage
