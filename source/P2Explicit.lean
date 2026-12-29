import FourthTwo

namespace Barycenter.Chen
open Finset Real Filter Triple
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

theorem explicit_two (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    (t:ℝ)^2 ≤ 256*(actual t).card*(log t)^2 ∧
    ((exceptions2 t).card:ℝ)*(log t)^A ≤ min ((actual t).card:ℝ) ((t:ℝ)^2) ∧
    ∀ n p : ℕ, 8*t ≤ n → n < 10*t → n ≤ 4*p → 4*p ≤ 3*n → (n,p)∉exceptions2 t →
      ∀ e : ℕ, e ≤ 1 →
      let m := 2*n+2*e
      (∃ q r : ℕ, q < m ∧ q.Prime ∧ (m-q).Prime ∧ r < m ∧ r.Prime ∧ q ≠ r ∧
        m ≤ 4*q ∧ 4*q ≤ 3*m ∧ Nat.dist (q+r) (4*p+2*e) ≤ 2 ∧
        1 < m-r ∧ (m-r).primeFactorsList.length ≤ 2 ∧
        ∀ l : ℕ, l.Prime → l ∣ m-r → t < l^12) ∧
      (∀ y : ℕ, Even y → Nat.dist y (4*p+2*e) ≤ 6 → (m%3=0 ∨ m%3=y%3) →
        ∃ q r : ℕ, q < m ∧ q.Prime ∧ (m-q).Prime ∧ r < m ∧ r.Prime ∧ q ≠ r ∧
          m ≤ 4*q ∧ 4*q ≤ 3*m ∧ q+r=y ∧
          1 < m-r ∧ (m-r).primeFactorsList.length ≤ 2 ∧
          ∀ l : ℕ, l.Prime → l ∣ m-r → t < l^12) := by
  filter_upwards [actual_lower,combined2 A,eventually_ge_atTop 16] with t hl hc ht
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc
  refine ⟨hl,le_min h₁ h₂,?_⟩
  intro n p hn hn' hp hp' hE e he
  constructor
  · obtain ⟨y,hd,_,q,r,⟨h₅,h₆,h₇⟩,hr,hr',hne,⟨hm,hm'⟩,hy,hs⟩ :=
      h₄ n p hn hn' ⟨hp,hp'⟩ hE e he
    exact ⟨q,r,h₅,h₆,h₇,hr,hr',hne,hm,hm',hy.symm ▸ hd,hs⟩
  intro y hy hd hg
  obtain ⟨u,hu⟩ := hy
  let j := (y+6-(4*p+2*e))/2
  unfold Nat.dist at hd
  have hj : j ≤ 6 := by unfold j;omega
  have hx : 4*p+2*e+2*j-6 = y := by unfold j;omega
  have hh := h₃ n p hn hn' ⟨hp,hp'⟩ hE e j he hj
  rw [hx] at hh
  obtain ⟨q,r,⟨h₅,h₆,h₇⟩,hr,hr',hne,⟨hm,hm'⟩,heq,hs⟩ := hh hg
  exact ⟨q,r,h₅,h₆,h₇,hr,hr',hne,hm,hm',heq,hs⟩

#print axioms explicit_two
end
end Barycenter.Chen
