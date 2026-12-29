import ExactFlowBands
namespace Barycenter.ExactFlow
open Finset Real Filter Spectrum BaryAverage Shadow P2Rows
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 4096
variable {t X m n p q i j k e a b c d v : ℕ} {σ τ : Bits} {M : Mask}


lemma supply (ht : threshold t) (hi : i∈Shadow.block t) (hp : p∈live t i) (he : e≤1)
    (hf : full (2*t) (2*i+e)) (hj : j≤6) (hc : legal p (2*i-p) e j) :
    many t (2*i+e) (Spectrum.center p e j) := by
  obtain ⟨ha,_,hs⟩ := live_info hp
  have hm := (hs e j he hj).1 hc
  have hx := mem_Ico.mp hi
  have hu : total p (2*i-p) e = 2*(2*i+e) := by
    have hv := ha.1
    unfold total
    omega
  rw [hu] at hm
  exact many_of_plenty ht (by omega) hf hm

def precise (i e : ℕ) := e=0 ∨ (2*i)%3≠0
def feasible (t i p e q : ℕ) :=
  q∈live (2*t) (2*i+e) ∧ Pair (2*(2*i+e)) q ∧ Mid (2*(2*i+e)) q ∧
  ∃ r, Pair (2*(2*i+e)) r ∧ q≠r ∧ Nat.dist (q+r) (4*p+2*e)≤2 ∧
    (precise i e → q+r=4*p+2*e)

lemma choose_center (ht : threshold t) (hi : i∈Shadow.block t) (hp : p∈live t i)
    (he : e≤1) :
    ∃ j∈Icc 2 4, legal p (2*i-p) e j ∧ (precise i e → j=3) := by
  obtain ⟨ha,hm,_⟩ := live_info hp
  have hx := mem_Ico.mp hi
  have hz := ht.1
  unfold Mid at hm
  obtain ⟨h₀,h₁,j,hj,hc⟩ := central_class ha.2.1 ha.2.2 (by omega) (by omega)
  rw [show p+(2*i-p)=2*i by omega] at h₁
  rcases (by omega : e=0 ∨ e=1) with rfl|rfl
  · exact ⟨3,by decide,h₀,fun _ => rfl⟩
  by_cases hh : (2*i)%3=0
  · exact ⟨j,hj,hc,by unfold precise;omega⟩
  exact ⟨3,by decide,h₁.mpr hh,fun _ => rfl⟩

theorem offers (ht : threshold t) (hi : i∈Shadow.block t) (hp : p∈live t i)
    (he : e≤1) (hf : full (2*t) (2*i+e)) :
    ∃ Q : Finset ℕ, exp (-40)*t < 4096*(Q.card:ℝ)*(log ↑(4*t:ℕ))^4 ∧
       ∀ q∈Q, feasible t i p e q := by
  obtain ⟨j,hj,hc,hf'⟩ := choose_center ht hi hp he
  have hj' := mem_Icc.mp hj
  refine ⟨_,supply ht hi hp he hf (by omega : j≤6) hc,fun q hq => ?_⟩
  obtain ⟨ha,hb,hq',r,hr,hne,hy,_⟩ := onward_fact hq
  refine ⟨ha,hb,hq',r,hr,hne,?_,?_⟩
  · unfold Spectrum.center at hy
    unfold Nat.dist
    omega
  intro h0
  have hj₀ := hf' h0
  unfold Spectrum.center at hy
  omega

def pick (t i p e : ℕ) := if h : ∃ q, feasible t i p e q then Classical.choose h else 0

theorem step (ht : threshold t) (hi : i∈Shadow.block t) (hp : p∈live t i)
    (he : e≤1) (hf : full (2*t) (2*i+e)) :
    feasible t i p e (pick t i p e) := by
  obtain ⟨Q,hh,hQ⟩ := offers ht hi hp he hf
  have hv : Q.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero,zero_mul] at hh
    exact hh.not_ge (by positivity)
  obtain ⟨q,hq⟩ := hv
  have hx : ∃ q, feasible t i p e q := ⟨q,hQ q hq⟩
  rw [pick,dite_eq_left hx]
  exact Classical.choose_spec hx

#print axioms supply
#print axioms offers
#print axioms step
end
end Barycenter.ExactFlow
