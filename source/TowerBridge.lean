import TowerKernel
import PrimeExits
namespace Barycenter.Tower
open Finset Real TowerMoment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {Q : Finset ℕ} {h D X A z K m k : ℕ} {R W C U : ℝ} {Δ : ℕ → ℕ}

def rest (z D : ℕ) := z.primesLE.filter fun q => ¬q ∣ D

lemma to_rough (hq : ∀ x∈Q, Member (2*X) (4*D) x) :
    goodPairs Q (rest z D) ⊆ roughPairs Q z := by
  intro v hv
  obtain ⟨hv₁,hv₂⟩ := mem_filter.mp hv
  obtain ⟨hx,hy⟩ := mem_product.mp hv₁
  obtain ⟨h₁,h₂,hp,i,hi⟩ := hq _ hx
  obtain ⟨h₃,h₄,hp',j,hj⟩ := hq _ hy
  rw [mul_assoc 4 D] at hi hj
  have h₅ : up v+1 = D*i+D*j := by unfold up; omega
  have h₆ : v.1+v.2 = 4*up v+2 := by omega
  refine mem_filter.mpr ⟨hv₁,?_⟩
  intro q hq' hh
  have hq₁ := (Nat.mem_primesLE.mp hq').2
  have hnd : ¬q ∣ D := by
    intro hd
    have hd' : q ∣ up v+1 := h₅.symm ▸ dvd_add (dvd_mul_of_dvd_left hd i) (dvd_mul_of_dvd_left hd j)
    exact hq₁.not_dvd_one ((Nat.dvd_add_right hh).mp hd')
  apply hv₂ ⟨q,mem_filter.mpr ⟨hq',hnd⟩⟩
  change (v.1:ZMod q)+v.2 = 2
  rw [←Nat.cast_add,h₆,Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr hh]
  simp

theorem rough_lower (hq : ∀ x∈Q,Member (2*X) (4*D) x)
    (hQ : Q.Nonempty) (hz : 1 ≤ z) (hd : Distribution Q (rest z D) K W)
    (hw : Budget (rest z D) Q.card (34*X) z K m R W C U) :
    factorV (rest z D) * (Q.card:ℝ)^2 ≤ 2*(roughPairs Q z).card := by
  have hp (q : ℕ) (h : q∈rest z D) := Nat.mem_primesLE.mp (mem_filter.mp h).1
  have hb (x : ℕ) (h : x∈Q) : 2 ≤ x ∧ x < 34*X := by
    obtain ⟨_,hx,hx',_⟩ := hq _ h
    exact ⟨hx'.two_le,by omega⟩
  refine (count_pairs (fun q h => (hp q h).2) (fun q h => (hp q h).1) hz hQ hb hd hw).trans ?_
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (to_rough hq))) (by norm_num)
open Diagonal

theorem extend_from_sieve_counted  (H : Tree h (2*X) (4*D) Q Δ)
    (hD : 0 < D) (hk : 0 < k) (hk' : 2*D ≤ X)
    (hz : Triple.ready X A z) (F : Finset ℕ)
    (hQ : Q.Nonempty) (hd : Distribution Q (rest z D) K W)
    (hw : Budget (rest z D) Q.card (34*X) z K m R W C U)
    (hr : Triple.scaleD X A*(Q.card:ℝ) +
      4*log X*((2*(X/(2*D)*k+Q.card*F.card)+Q.card:ℕ):ℝ) < factorV (rest z D) * (Q.card:ℝ)^2 / 2) :
    ∃ d : ℕ, ∃ P : Finset ℕ, 0 < d ∧ d ≤ X ∧ 2*D ∣ d ∧ d∉F ∧ k ≤ P.card ∧
      Tree (h+1) X D P (fun i => if i=0 then d else Δ (i-1)) := by
  have hl := rough_lower (on_tree H) hQ (show 1 ≤ z by have := hz.2.2.1; omega) hd hw
  exact extend_from_sieve H hD hk hk' hz F (hr.trans_le (by linarith only [hl]))

theorem two_branches_counted {V : Finset ℕ} (H : BothTree h (2*X) (4*D) Q Δ)
    (hD : 0 < D) (hk : (scarce (48*X)).card+2 < k) (hk' : 2*D ≤ X)
    (hz : Triple.ready X A z) (F : Finset ℕ)
    (hQ : Q.Nonempty) (hd : Distribution Q (rest z D) K W)
    (hw : Budget (rest z D) Q.card (34*X) z K m R W C U)
    (hr : Triple.scaleD X A*(Q.card:ℝ) +
      4*log X*((2*(X/(2*D)*k+Q.card*F.card)+Q.card:ℕ):ℝ) < factorV (rest z D) * (Q.card:ℝ)^2 / 2)
    (hu : ∀ p : ℕ,Member X D p → distances (48*X) p 0 ⊆ V)
    (hU : V.Nonempty)
    (bad : ℕ → Finset ℕ)
    (hb : ∀ d : ℕ, 0 < d → d ≤ X → d∉F →
      32*((bad d).card:ℝ)*(log (48*X:ℕ))^2 ≤ (48*X:ℕ)) :
    ∃ d v : ℕ, ∃ P : Finset ℕ, 0 < d ∧ d ≤ X ∧ 2*D ∣ d ∧ d∉F ∧
      v∈V ∧ v∉bad d ∧
      ((k-((scarce (48*X)).card+2):ℕ):ℝ)*((48*X:ℕ):ℝ) ≤
        32*(log (48*X:ℕ))^2*V.card*(P.card:ℝ) ∧
      (∀ p∈P,v∈distances (48*X) p 0) ∧
      BothTree (h+1) X D P (fun i => if i=0 then d else Δ (i-1)) := by
  have hl := rough_lower (on_both H) hQ (show 1 ≤ z by have := hz.2.2.1; omega) hd hw
  exact two_branches H hD hk hk' hz F (hr.trans_le (by linarith only [hl])) hu hU bad hb
end
end Barycenter.Tower
#print axioms Barycenter.Tower.to_rough
#print axioms Barycenter.Tower.rough_lower
#print axioms Barycenter.Tower.extend_from_sieve_counted
#print axioms Barycenter.Tower.two_branches_counted
