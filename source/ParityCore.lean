-- Exact Liouville sums for the P₂ candidate sets in AbundantTwo.
import AbundantTwo
namespace Barycenter.Parity
open Finset Real Filter Triple AbundantTwo Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {t m n y q r s p u e j : ℕ} {w : ℕ → ℝ}


def liouvilleSign (s : ℕ) : ℝ := (-1:ℝ)^s.primeFactorsList.length
def fourth (m y q : ℕ) := m-(y-q)
def trueSet (t m y : ℕ) := (tickets t m y).filter fun q => (fourth m y q).Prime

def mass (t m y : ℕ) (w : ℕ → ℝ) := ∑ q∈tickets t m y,w q
def signedMass (t m y : ℕ) (w : ℕ → ℝ) :=
  ∑ q∈tickets t m y,w q * liouvilleSign (fourth m y q)
def primeMass (t m y : ℕ) (w : ℕ → ℝ) := ∑ q∈trueSet t m y,w q

def T (t m y : ℕ) : ℝ := (tickets t m y).card
def S (t m y : ℕ) := ∑ q∈tickets t m y,liouvilleSign (fourth m y q)

lemma ticket_info (h : q ∈ tickets t m y) :
    Pair m q ∧ y-q < m ∧ (y-q).Prime ∧ q ≠ y-q ∧ Mid m q ∧ q+(y-q)=y ∧
    Strict2 t (fourth m y q) := by
  obtain ⟨_,r,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := mem_filter.mp h
  unfold fourth
  rw [show y-q=r by omega]
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

lemma strict_prime (hp : s.Prime) (ht : t < s^12) : Strict2 t s := by
  refine ⟨hp.one_lt,by simp [Nat.primeFactorsList_prime hp],?_⟩
  intro l hl hd
  rwa [(Nat.prime_dvd_prime_iff_eq hl hp).mp hd]

lemma prime_zero (hp : s.Prime) : Strict2 0 s :=
  strict_prime hp (pow_pos hp.pos _)

lemma split_composite (h : Strict2 t s) (hn : ¬s.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a*b=s ∧ s.primeFactorsList = [a,b] ∧ t<a^12 ∧ t<b^12 := by
  have h₀ := h.1
  have h₁ := h.2.1
  have hx := Nat.prod_primeFactorsList (n:=s) (by omega)
  have hp : ∀ a∈s.primeFactorsList,a.Prime := fun _ ha => Nat.prime_of_mem_primeFactorsList ha
  cases he : s.primeFactorsList with
  | nil => exact False.elim ((Nat.primeFactorsList_ne_nil s).mpr h₀ he)
  | cons a l =>
    cases l with
    | nil =>
      rw [he] at hp hx
      have ha := hp a (by simp)
      exact False.elim (hn (by simpa [←hx] using ha))
    | cons b l =>
      rw [he] at hp hx h₁
      have ha := hp a (by simp)
      have hb := hp b (by simp)
      have hl : l=[] := by simpa using h₁
      subst l
      have hs : a*b=s := by simpa using hx
      exact ⟨a,b,ha,hb,hs,rfl,h.2.2 a ha (by rw [←hs];exact dvd_mul_right _ _),
        h.2.2 b hb (by rw [←hs];exact dvd_mul_left _ _)⟩

lemma sign_formula (h : Strict2 t s) :
    liouvilleSign s = if s.Prime then -1 else 1 := by
  unfold liouvilleSign
  split
  next hp => simp [Nat.primeFactorsList_prime hp]
  next hn =>
    obtain ⟨a,b,_,_,_,he,_,_⟩ := split_composite h hn
    norm_num [he]

theorem weighted_identity (t m y : ℕ) (w : ℕ → ℝ) :
    2 * primeMass t m y w = mass t m y w - signedMass t m y w := by
  unfold primeMass trueSet mass signedMass
  rw [sum_filter,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  rw [sign_formula (ticket_info hq).2.2.2.2.2.2]
  split <;> ring

theorem identity (t m y : ℕ) :
    2 * ((trueSet t m y).card:ℝ) = T t m y - S t m y := by
  simpa only [primeMass,mass,signedMass,T,S,one_mul,sum_const,nsmul_eq_mul,mul_one]
    using weighted_identity t m y (fun _ => 1)

theorem weighted_gap (hw : ∀ q∈tickets t m y, 0 ≤ w q) :
    signedMass t m y w < mass t m y w ↔
      ∃ q∈tickets t m y, 0 < w q ∧ (fourth m y q).Prime := by
  have hi := weighted_identity t m y w
  have hv : signedMass t m y w < mass t m y w ↔ 0 < primeMass t m y w :=
    ⟨fun h => by linarith only [h,hi], fun h => by linarith only [h,hi]⟩
  rw [hv,primeMass]
  constructor
  · intro h
    by_contra! hh
    exact h.not_ge (sum_nonpos fun q hq =>
      le_of_not_gt (fun he => hh q (mem_filter.mp hq).1 he (mem_filter.mp hq).2))
  rintro ⟨q,hq,hwq,hp⟩
  exact hwq.trans_le (single_le_sum
    (fun a ha => hw a (mem_filter.mp ha).1) (mem_filter.mpr ⟨hq,hp⟩ : q∈trueSet t m y))

theorem gap_iff :
    S t m y < T t m y ↔ ∃ q∈tickets t m y,(fourth m y q).Prime := by
  simpa [signedMass,mass,S,T] using
    (weighted_gap (t:=t) (m:=m) (y:=y) (w:=fun _ => 1) (fun _ _ => zero_le_one))

#print axioms split_composite
#print axioms sign_formula
#print axioms weighted_identity
#print axioms identity
#print axioms weighted_gap
#print axioms gap_iff
end
end Barycenter.Parity
