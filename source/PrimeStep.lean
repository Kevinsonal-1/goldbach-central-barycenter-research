import PrimeRoutes
namespace Barycenter.Routes
open Finset Real Filter Shadow P2Rows
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {t n m p q i j k e b c d a v u y z : ℕ} {σ τ : Bits} {M : Mask}


def stepOK (v t i p e : ℕ) (allPrime : Bool) (q : ℕ) :=
  let m := 2*(2*i)+2*e
  let target := 4*p+2*e
  q∈labels (2*t) (2*i+e) ∧ Pair m q ∧ Mid m q ∧
    ∃ r : ℕ, r < m ∧ r.Prime ∧ q≠r ∧
    if allPrime then
      (m-r).Prime ∧
      (Nat.dist (q+r) target:ℝ)*(log t)^v ≤ t+2*(log t)^v
    else Chen.Strict2 t (m-r) ∧ Nat.dist (q+r) target ≤ 2

lemma close_shift (hp : 2≤p) (e m : ℕ) :
    ∃ j≤6, m%3=(4*p+2*e+2*j-6)%3 ∧ Nat.dist (4*p+2*e+2*j-6) (4*p+2*e) ≤ 2 := by
  let j := 4 - ((2*p+e+1+m)%3)
  exact ⟨j,by unfold j;omega,by unfold j;omega,by unfold Nat.dist j;omega⟩

lemma can_step (ht : 1≤t) (hl : 4 ≤ log t) (hp : p∈labels t i)
    (h : success t i p e) (hr : fourTargets v t i e) (mode : Bool) :
    ∃ q, stepOK v t i p e mode q := by
  cases mode with
  | false =>
    obtain ⟨hq,y,hy,_,htk⟩ := chosen h
    obtain ⟨_,r,hq₁,hr₁,hr₂,hd,hq₂,h₀,h₁⟩ := mem_filter.mp htk
    exact ⟨policy t i p e,hq,hq₁,hq₂,r,hr₁,hr₂,hd,h₁,by rwa [h₀]⟩
  | true =>
    obtain ⟨hpr,hmid⟩ := parent_mem.mp ((mem_filter.mp hp).1)
    obtain ⟨j,hj,hm,hy⟩ := close_shift hpr.2.1.two_le e (2*(2*i)+2*e)
    obtain ⟨z,hz,_,Q,hQ,hn,hq⟩ := hr p hmid j hj (Or.inr hm) 1 (by decide)
        (by rw [Nat.cast_one];exact one_le_pow₀ (by linarith only [hl]))
    have he : Q.Nonempty := by
      by_contra h₀
      rw [not_nonempty_iff_eq_empty.mp h₀,card_empty,Nat.cast_zero,mul_zero] at hn
      exact hn.not_gt (Nat.cast_pos.mpr ht)
    obtain ⟨q,hq'⟩ := he
    obtain ⟨r,hq₁,hr₁,hne,hq₂,hqr⟩ := hq _ hq'
    rw [show 2*(2*i+e)=2*(2*i)+2*e by omega] at hq₁ hr₁ hq₂
    refine ⟨q,hQ hq',hq₁,hq₂,r,hr₁.1,hr₁.2.1,hne,hr₁.2.2,?_⟩
    have hx : Nat.dist (q+r) (4*p+2*e) ≤ Nat.dist z (4*p+2*e+2*j-6)+2 := by
      unfold Nat.dist at *;omega
    have hh : (Nat.dist (q+r) (4*p+2*e):ℝ) ≤ (Nat.dist z (4*p+2*e+2*j-6):ℝ)+2 :=
      by exact_mod_cast hx
    linarith only [hz,mul_le_mul_of_nonneg_right hh (pow_nonneg (log_natCast_nonneg t) v)]

#print axioms can_step
end
end Barycenter.Routes
