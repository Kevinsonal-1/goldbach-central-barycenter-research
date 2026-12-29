import NinePool
import NineCount
namespace Barycenter.RowEight.Nine
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


open RowsPrime Rect LocalFourth
variable {r y j q : ℕ}

def Ready (n r e j : ℕ) : Prop :=
  (2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*r+2*e+2*j)%3

def offset (e j : ℕ) : ℤ := 2*e + 2*j - 6

lemma fiber_geo (ht : 16 ≤ t) (he : e ≤ 1) (hj : j ≤ 6)
    (hy : y∈fibers t r e j) : 12*t ≤ y ∧ y ≤ 14*t+16 ∧ Positioned t (offset e j) y := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  obtain ⟨ha,hb,hc,_⟩ := prime_range hp
  unfold goal
  exact ⟨by omega,by omega,p,by omega,hc,by unfold offset;omega⟩

lemma fiber_box (ht : 16 ≤ t) (hn : 8*t ≤ n) (hu : n < 10*t) (he : e ≤ 1)
    (hj : j ≤ 6) (hy : y∈fibers t r e j) :
    Triple.box t (6*t) (2*n+2*e) y ∧ y < 2*n+2*e := by
  obtain ⟨ha,hb,_⟩ := fiber_geo ht he hj hy
  exact ⟨⟨ht,by omega,by omega,by omega,by omega,Or.inl ⟨by omega,rfl⟩⟩,by omega⟩

lemma fiber_clean (hc : Ready n r e j) (hy : y∈fibers t r e j) :
    Clean (2*n+2*e) y := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  obtain ⟨ha,_,_,hb⟩ := prime_range hp
  unfold Nat.ModEq at hb
  unfold Ready at hc
  unfold Clean goal
  omega

lemma fiber_hits (ht : 16 ≤ t) (hn : 8*t ≤ n) (hu : n < 10*t) (he : e ≤ 1)
    (hj : j ≤ 6) (hy : y∈fibers t r e j) :
    hits t (6*t) (2*n+2*e) y ≤ count (2*n+2*e) y := by
  unfold hits count
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q hq
  obtain ⟨h₁,h₂,_,h₃,h₄⟩ := seats_ok (fiber_box ht hn hu he hj hy).1 hq
  obtain ⟨ha,hb,_⟩ := fiber_geo ht he hj hy
  obtain ⟨hq₁,hq₂⟩ := mem_Ioc.mp (mem_filter.mp hq).1
  exact in_work.mpr ⟨in_labels.mpr ⟨h₁,h₃⟩,by omega,
    in_labels.mpr ⟨h₂,by unfold Mid;omega⟩⟩

def residue3 (n : ℕ) := if n%3=1 then 2 else 1
def shift3 (n : ℕ) := if n%3=0 then 4 else 3
lemma selected (n e : ℕ) :
    residue3 n∈Icc 1 2 ∧ n%3 ≠ residue3 n ∧ shift3 n ≤ 6 ∧
    Ready n (residue3 n) e (shift3 n) := by
  unfold Ready residue3 shift3
  rw [mem_Icc]
  split_ifs <;> omega

lemma parent_geo (ht : 16 ≤ t) (hn : 8*t ≤ n) (hu : n < 10*t) (hp : p∈primes t r) :
    Mid n p ∧ 2*p < n := by
  obtain ⟨ha,hb,_⟩ := prime_range hp
  unfold Mid
  omega

lemma parent_unit (ht : 16 ≤ t) (hn : 8*t ≤ n) (hen : Even n)
    (hp : p∈primes t (residue3 n)) : (n-p).Coprime 6 := by
  obtain ⟨ha,hb,hc,hd⟩ := prime_range hp
  rw [Nat.even_iff] at hen
  have ho := hc.eq_two_or_odd
  obtain ⟨ha',hb',_⟩ := selected n 0
  have := mem_Icc.mp ha'
  unfold Nat.ModEq at hd
  have hx : (n-p)%6=1 ∨ (n-p)%6=5 := by omega
  rw [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec]
  rcases hx with h|h <;> rw [h] <;> decide

#print axioms fiber_clean
#print axioms fiber_hits
#print axioms parent_unit
end
end Barycenter.RowEight.Nine
