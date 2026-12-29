import IntervalEstimate
import ParityCore
namespace Barycenter.FiberGap
open Finset Real Filter Spectrum BaryAverage Parity
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 4096
variable {X n p e j t m q r A : ℕ}

lemma fits (hx : 128≤X) (hn : 2*X≤n) (hp : p∈parents n)
    (hj : j≤6) (ht : t≤(X/2)^12)
    {u : ℕ × ℕ} (hu : u∈band (2*n+2*e) (Spectrum.center p e j) 4 (X/64)) :
    u.1 ∈ trueSet t (2*n+2*e) (4*p+2*e+2*j-6) := by
  obtain ⟨q,r⟩ := u
  obtain ⟨hf,_,hw⟩ := mem_filter.mp hu
  obtain ⟨ha,hne,hm,hy⟩ := mem_filter.mp hf
  obtain ⟨hq,hr⟩ := mem_product.mp ha
  have hq' := label_mem.mp hq
  have hr' := label_mem.mp hr
  have hpc := (mem_filter.mp hp).2
  dsimp only at hw hy hne hm hq' hr' ⊢
  unfold mid at hpc
  unfold Spectrum.center Nat.dist at hw
  unfold Spectrum.center at hy
  have he : q+r=4*p+2*e+2*j-6 := by omega
  have hs : X/2 < 2*n+2*e-r := by omega
  have hg := strict_prime hr'.2.2
    (ht.trans_lt (Nat.pow_lt_pow_left hs (by decide : (12:ℕ)≠0)))
  refine mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr hq'.1,r,hq',hr'.1,hr'.2.1,hne,hm,he,hg⟩,?_⟩
  unfold fourth
  rw [←he,Nat.add_sub_cancel_left]
  exact hr'.2.2

lemma inject (m A H : ℕ) : Set.InjOn Prod.fst (band m A 4 H : Set (ℕ × ℕ)) := by
  rintro ⟨q,r⟩ h₁ ⟨u,v⟩ h₂ h
  have h₃ := (mem_filter.mp (mem_filter.mp h₁).1).2.2.2
  have h₄ := (mem_filter.mp (mem_filter.mp h₂).1).2.2.2
  dsimp only at h h₃ h₄
  exact Prod.ext h (show r=v by omega)

def gap (X n p e j t : ℕ) :=
  let m := 2*n+2*e
  let y := 4*p+2*e+2*j-6
  exp (-40)*X < 4096*(T t m y - S t m y)*(log X)^4

theorem every_level (hx : 128≤X) (hn : 2*X≤n) (hp : p∈parents n)
    (ha : AllBands (X/64) 4 (2*log X) p (n-p))
    (he : e≤1) (hj : j≤6) (hl : legal p (n-p) e j) (ht : t≤(X/2)^12) :
    gap X n p e j t := by
  have hh := (ha e j he hj).1 hl
  have hp' := (label_mem.mp (mem_filter.mp hp).1).1
  have h₀ : total p (n-p) e=2*n+2*e := by unfold total;omega
  unfold plenty at hh
  rw [h₀] at hh
  let D := band (2*n+2*e) (Spectrum.center p e j) 4 (X/64)
  let P := trueSet t (2*n+2*e) (4*p+2*e+2*j-6)
  have hc : D.card ≤ P.card := by
    rw [←card_image_of_injOn (inject ..)]
    apply card_le_card
    intro q hq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
    exact fits hx hn hp hj ht hu
  have hw : (X:ℝ) ≤ 128*((X/64:ℕ):ℝ) := by exact_mod_cast (show X≤128*(X/64) by omega)
  unfold gap
  dsimp only
  rw [←Parity.identity]
  change exp (-40)*X < 4096*(2*(P.card:ℝ))*(log X)^4
  change exp (-40)*((X/64:ℕ):ℝ)<4*(D.card:ℝ)*(2*log X)^4 at hh
  linarith only [mul_le_mul_of_nonneg_left hw (exp_pos (-40)).le,hh,
    mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc) (show 0 ≤ (log X)^4 by positivity)]

#print axioms fits
#print axioms every_level
end
end Barycenter.FiberGap
