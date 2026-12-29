import RowCount
namespace Barycenter.RowEight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open AnalyticNumberTheory.AdditiveNumberTheory

lemma pexp (hp : p.Prime) :
    exp ((p:ℝ)⁻¹) ≤ 1 + 1 / ((p:ℝ) - 1) := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h₁ : 0 < (p:ℝ)-1 := by linarith
  have h₂ : 0 < (p:ℝ) := by linarith
  have h₃ : 0 < 1 + 1 / ((p:ℝ) - 1) := by positivity
  rw [←Real.le_log_iff_exp_le h₃]
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h₃)
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ h₃]
  field_simp
  nlinarith

lemma prod_bad (he : Even m) (hm : 0 < m) (S : Finset ℕ)
    (hp : ∀ p∈S, p.Prime) :
    (1:ℝ)/2 ≤ ∏ p∈S \ m.primeFactors, (1 + singularTermBinary p m) := by
  let J := S \ m.primeFactors
  let shift (p : ℕ) := p-1
  have good (p : ℕ) (h : p∈J) : p.Prime ∧ ¬ p∣m ∧ 3 ≤ p := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    have hc := hp p ha
    have hnd : ¬ p ∣ m := fun h => hb (Nat.mem_primeFactors.mpr ⟨hc,h,hm.ne'⟩)
    have hn : p ≠ 2 := fun eq => hnd (eq.symm ▸ even_iff_two_dvd.mp he)
    have := hc.two_le
    exact ⟨hc,hnd,by omega⟩
  have hs : ∀ n∈J.image shift, 2≤n := by
    intro n hn
    obtain ⟨p,hpJ,rfl⟩ := mem_image.mp hn
    have := (good p hpJ).2.2
    unfold shift
    omega
  have hinj : Set.InjOn shift J := by
    intro p hpJ q hqJ h
    have := (good p hpJ).2.2
    have := (good q hqJ).2.2
    unfold shift at h
    omega
  have hx := AnalyticNumberTheory.AnalyticTools.half_le_prod_one_sub_inv_sq hs
  rw [prod_image hinj] at hx
  refine hx.trans_eq (prod_congr rfl ?_)
  intro p hpJ
  obtain ⟨ha,hb,_⟩ := good p hpJ
  unfold shift
  rw [singularTermBinary_prime ha,ite_eq_right hb,Nat.cast_sub ha.one_lt.le,Nat.cast_one]
  ring

lemma prod_good (m : ℕ) :
    inflation m ≤ ∏ p∈m.primeFactors, (1 + singularTermBinary p m) := by
  rw [inflation,loss,Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => (exp_pos _).le)
  intro p hp
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  rw [singularTermBinary_prime hp,ite_eq_left hd]
  exact pexp hp

theorem series_floor (he : Even m) (hm : 0 < m) :
    inflation m / 2 ≤ goldbachBinarySingularSeries m := by
  obtain ⟨ha,hb⟩ := goldbachBinarySingularSeries_eq_tprod hm
  rw [hb]
  refine ge_of_tendsto ha.hasProd ?_
  let factors : Finset Nat.Primes :=
    m.primeFactors.attach.image (fun p => ⟨p.1,(Nat.mem_primeFactors.mp p.2).1⟩)
  filter_upwards [eventually_ge_atTop factors] with S hS
  let V := S.image (fun p : Nat.Primes => (p:ℕ))
  have hs : m.primeFactors ⊆ V := by
    intro p hp
    let q : Nat.Primes := ⟨p,(Nat.mem_primeFactors.mp hp).1⟩
    refine mem_image.mpr ⟨q,hS ?_,rfl⟩
    exact mem_image.mpr ⟨⟨p,hp⟩,mem_attach _ _,rfl⟩
  have hp : ∀ p∈V, p.Prime := by
    intro p h
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact q.2
  have hx := mul_le_mul (prod_bad he hm _ hp) (prod_good m) (inflation_pos m).le
    (by linarith only [prod_bad he hm _ hp])
  rw [prod_sdiff hs] at hx
  unfold V at hx
  have hinj : Function.Injective (fun p : Nat.Primes => (p:ℕ)) := Subtype.val_injective
  rw [prod_image hinj.injOn] at hx
  exact (by rw [show inflation m / 2 = 1 / 2 * inflation m by ring]; exact hx)

#print axioms series_floor
end
end Barycenter.RowEight
