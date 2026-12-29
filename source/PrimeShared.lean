-- Common true prime children for arbitrary prescribed tuples of retained genuine parents.
-- Partial result. Compile PrimeWindows first.
import PrimeWindows

-- CommonSample
namespace Barycenter.NearFour
open Finset Filter Real Diagonal
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {t N k l a b u h d r w n p s e : ℕ} {P Q U : Finset ℕ} {H : ℝ}
variable {A B : ℕ → Finset ℕ}

def tuples {α : Type} (S : Finset α) (k : ℕ) : Finset (Fin k → α) :=
  Fintype.piFinset (fun _ => S)

lemma tuples_count {α : Type} (S : Finset α) (k : ℕ) :
    (tuples S k).card = S.card^k := by simp [tuples]

def agree (U : Finset ℕ) (A : ℕ → Finset ℕ) (f : Fin k → ℕ) :=
  U.filter fun q => ∀ i, q∈A (f i)

def rejects (U : Finset ℕ) (A B : ℕ → Finset ℕ) (l : ℕ) (f : Fin k → ℕ) :=
  if U.card^(l-1) ≤ (agree U A f).card^l ∧ U.card^(l-1) ≤ (agree U B f).card^l then
    (∅ : Finset (Fin (l*(k+1)) → ℕ × ℕ))
  else tuples (agree U A f ×ˢ agree U B f) (l*(k+1))

def taint (P U : Finset ℕ) (A B : ℕ → Finset ℕ) (l k : ℕ) :=
  (tuples P k).biUnion (rejects U A B l)

lemma rejects_size (U : Finset ℕ) (A B : ℕ → Finset ℕ) (hl : 0 < l)
    (f : Fin k → ℕ) :
    (rejects U A B l f).card ≤ U.card^((2*l-1)*(k+1)) := by
  have h₁ : (agree U A f).card ≤ U.card := card_filter_le ..
  have h₂ : (agree U B f).card ≤ U.card := card_filter_le ..
  unfold rejects
  split
  · simp
  next he =>
    rw [tuples_count,card_product,pow_mul,pow_mul,mul_pow,show 2*l-1=l-1+l by omega,pow_add U.card (l-1) l]
    apply Nat.pow_le_pow_left
    by_cases hs : U.card^(l-1) ≤ (agree U A f).card^l
    · have hi := (lt_of_not_ge (fun hh => he ⟨hs,hh⟩)).le
      rw [mul_comm]
      exact Nat.mul_le_mul hi (Nat.pow_le_pow_left h₁ _)
    exact Nat.mul_le_mul (lt_of_not_ge hs).le (Nat.pow_le_pow_left h₂ _)

lemma taint_size (hs : P ⊆ U) (A B : ℕ → Finset ℕ) (hl : 0 < l) (k : ℕ) :
    (taint P U A B l k).card*U.card ≤ (tuples (U ×ˢ U) (l*(k+1))).card := by
  have hx := card_biUnion_le (s:=tuples P k) (t:=rejects U A B l)
  have hh := hx.trans (sum_le_sum fun i _ => rejects_size U A B hl i)
  rw [sum_const,smul_eq_mul,tuples_count] at hh
  refine (Nat.mul_le_mul_right U.card
    (hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_le_card hs) k)))).trans_eq ?_
  rw [tuples_count,card_product,←sq,←pow_add,←pow_succ]
  have he : k+(2*l-1)*(k+1)+1 = 2*(l*(k+1)) := by
    have := Nat.sub_add_cancel (show 1 ≤ 2*l by omega)
    linarith only [congrArg (fun x : ℕ => x*(k+1)) this]
  rw [he,pow_mul]
end
end Barycenter.NearFour

namespace Barycenter.NearFour
open Finset Filter Real Diagonal
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {t N k l a b u h d r w n p s e : ℕ} {P Q U : Finset ℕ} {H : ℝ}
variable {A B : ℕ → Finset ℕ}

lemma prune {X : Type} [DecidableEq X] (S T : Finset X)
    {C : ℝ} (hc : 0 < C) (hn : 2*C ≤ N)
    (hs : (H:ℝ) ≤ C*S.card) (ht : (T.card:ℝ)*N ≤ H) :
    H ≤ 2*C*((S \ T).card:ℝ) := by
  have hh := (Nat.cast_le (α:=ℝ)).mpr (card_le_card_sdiff_add_card (s:=S) (t:=T))
  rw [Nat.cast_add] at hh
  linarith only [hs,ht,mul_le_mul_of_nonneg_left hh hc.le,
    mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg T.card)]

theorem joint (hk : 0 < k) (hl : 0 < l) (hs : P ⊆ U)
    (hH : 0 < H) (hn : 2*(H^2)^(l*(k+1)) ≤ U.card)
    (ha : ∀ p∈P,A p ⊆ U ∧ (U.card:ℝ) ≤ H*(A p).card)
    (hb : ∀ p∈P,B p ⊆ U ∧ (U.card:ℝ) ≤ H*(B p).card) :
    ∃ J ⊆ P, (P.card:ℝ) ≤ 2*(H^2)^(l*(k+1))*(J.card:ℝ) ∧
      ∀ f : Fin k → ℕ, (∀ i, f i∈J) →
        U.card^(l-1) ≤ (agree U A f).card^l ∧ U.card^(l-1) ≤ (agree U B f).card^l := by
  let M := l*(k+1)
  let Z := tuples (U ×ˢ U) M
  let T := taint P U A B l k
  let D := fun p => tuples (A p ×ˢ B p) M \ T
  have hz₁ : 0 < (U.card:ℝ) := lt_of_lt_of_le (by positivity) hn
  have hz₂ : 0 < U.card := by exact_mod_cast hz₁
  have hz : Z.Nonempty := by
    rw [←card_pos,tuples_count,card_product]
    positivity
  have sub (p : ℕ) (hp : p∈P) : D p ⊆ Z := by
    intro f hf
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := mem_product.mp (Fintype.mem_piFinset.mp (mem_sdiff.mp hf).1 i)
    exact mem_product.mpr ⟨(ha p hp).1 hi.1,(hb p hp).1 hi.2⟩
  have size (p : ℕ) (hp : p∈P) :
      (Z.card:ℝ) ≤ 2*(H^2)^M*((D p).card:ℝ) := by
    apply prune _ T (by positivity) hn
    · rw [tuples_count,tuples_count,card_product,card_product,Nat.cast_pow,Nat.cast_pow,
        Nat.cast_mul,Nat.cast_mul,←mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have ht := mul_le_mul (ha p hp).2 (hb p hp).2 (Nat.cast_nonneg _) (by positivity)
      linarith only [ht]
    exact_mod_cast taint_size hs A B hl k
  obtain ⟨z,_,hh⟩ := popular P Z hz D sub _ (by positivity) size
  refine ⟨P.filter (fun p => z∈D p),filter_subset _ _,hh,?_⟩
  intro f hf
  by_contra he
  have hp (i : Fin k) := mem_filter.mp (hf i)
  have hn₀ (i : Fin k) := mem_sdiff.mp (hp i).2
  have hf' : f∈tuples P k := Fintype.mem_piFinset.mpr fun i => (hp i).1
  have hz' : z∈rejects U A B l f := by
    rw [rejects,ite_eq_right he]
    apply Fintype.mem_piFinset.mpr
    intro j
    have h₁ (i : Fin k) := mem_product.mp (Fintype.mem_piFinset.mp (hn₀ i).1 j)
    let i : Fin k := ⟨0,by omega⟩
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(ha _ (hp i).1).1 (h₁ i).1,fun i => (h₁ i).1⟩,
      mem_filter.mpr ⟨(hb _ (hp i).1).1 (h₁ i).2,fun i => (h₁ i).2⟩⟩
  exact (hn₀ ⟨0,by omega⟩).2 (mem_biUnion.mpr ⟨f,hf',hz'⟩)
end
end Barycenter.NearFour

namespace Barycenter.NearFour
open Finset Filter Real Diagonal
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {t N k l a b u h d r w n p s e : ℕ} {P Q U : Finset ℕ} {H : ℝ}
variable {A B : ℕ → Finset ℕ}

open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
def palette (t : ℕ) := range (100*t)
def fits (n e p q : ℕ) :=
  let m := 2*n+2*e
  ∃ r : ℕ, Pair m q ∧ Pair m r ∧ q ≠ r ∧ Mid m q ∧ Mid m r ∧ q+r=4*p+2*e
def seatsAt (t n e p : ℕ) := (palette t).filter (fits n e p)

lemma seats_estimate (hl : Large t) (ht : 48 ≤ t) (hn : n ≤ 34*t)
    (he : e ≤ 1) (hx : abundant n e p t) :
    seatsAt t n e p ⊆ palette t ∧
      ((palette t).card:ℝ) ≤ (log t)^9*((seatsAt t n e p).card:ℝ) := by
  obtain ⟨Q,hq,hc⟩ := hx
  have hs : Q ⊆ seatsAt t n e p := by
    intro q hq
    have hi := hc q hq
    refine mem_filter.mpr ⟨mem_range.mpr ?_,hi⟩
    obtain ⟨r,hi,_⟩ := hi
    have := hi.1
    omega
  refine ⟨filter_subset ..,?_⟩
  have he₀ : log (48*t:ℕ) ≤ 2*log t := by
    have h := log_le_log (by positivity : 0 < ((48*t:ℕ):ℝ))
      (by exact_mod_cast (show 48*t ≤ t^2 by nlinarith) : ((48*t:ℕ):ℝ) ≤ (t:ℝ)^2)
    rwa [Real.log_pow,Nat.cast_ofNat] at h
  have hf : (factor t)^2 ≤ 4096^2*(log t)^8 := by
    unfold factor
    linarith only [pow_le_pow_left₀ (log_natCast_nonneg _) he₀ 8]
  have hw : 100*(2*(factor t)^2) ≤ (log t)^9 := by
    linarith only [hf,mul_le_mul_of_nonneg_right (show 100*2*4096^2 ≤ log t by linarith only [hl.h₁])
      (pow_nonneg (log_natCast_nonneg t) 8)]
  rw [palette,card_range,Nat.cast_mul,Nat.cast_ofNat]
  rw [Nat.cast_mul,Nat.cast_ofNat] at hq
  have hh := mul_le_mul hw (by exact_mod_cast card_le_card hs : (Q.card:ℝ) ≤ (seatsAt t n e p).card)
    (Nat.cast_nonneg _) (pow_nonneg (log_natCast_nonneg t) _)
  linarith only [hh,hq,Nat.cast_nonneg (α:=ℝ) t]
end
end Barycenter.NearFour

-- CommonResult
namespace Barycenter.NearFour
open Finset Filter Real Diagonal
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {t N k l a b u h d r w n p s e : ℕ} {P Q U : Finset ℕ} {H : ℝ}
variable {A B : ℕ → Finset ℕ}

open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect

def budget (t k l : ℕ) := 2*(((log t)^9)^2)^(l*(k+1))
def Shared (t n k l : ℕ) (J : Finset ℕ) :=
  ∀ f : Fin k → ℕ, (∀ i, f i∈J) → ∀ e : ℕ, e ≤ 1 →
    ∃ S : Finset ℕ, (100*t)^(l-1) ≤ S.card^l ∧ ∀ q∈S, ∀ i, fits n e (f i) q

lemma selection (hl : Large t) (ht : 48 ≤ t) (hn : n ≤ 34*t)
    (hP : ∀ p∈P, Realized t u h d r w n p)
    (hk : 0 < k) (hx : 0 < l) (hc : budget t k l ≤ 100*t) :
    ∃ J ⊆ P, (P.card:ℝ) ≤ budget t k l*(J.card:ℝ) ∧ Shared t n k l J := by
  have hs : P ⊆ palette t := by
    intro p hp
    have h₁ := (hP p hp).2.2.2.2.1.1
    exact mem_range.mpr (by omega)
  have hl₀ : 0 < log t := by linarith only [hl.h₁]
  have hu (p : ℕ) (hp : p∈P) (e : ℕ) (he : e ≤ 1) :=
    seats_estimate hl ht hn he ((hP p hp).2.2.2.2.2.2 e he).1
  obtain ⟨J,hj,hR,H⟩ := joint hk hx hs (by positivity : 0 < (log t)^9)
    (by rw [palette,card_range,Nat.cast_mul,Nat.cast_ofNat];exact hc)
    (A:=seatsAt t n 0) (B:=seatsAt t n 1)
    (fun p hp => hu p hp 0 (by decide)) (fun p hp => hu p hp 1 le_rfl)
  refine ⟨J,hj,hR,?_⟩
  intro f hf e he
  refine ⟨agree (palette t) (seatsAt t n e) f,?_,fun q hq i =>
    (mem_filter.mp ((mem_filter.mp hq).2 i)).2⟩
  have hy := H f hf
  rw [palette,card_range] at hy
  interval_cases e
  · exact hy.1
  exact hy.2

def Cluster (t u h d r w n k l b : ℕ) :=
  ∃ J : Finset ℕ, (w:ℝ) ≤ (log t)^(4*b+15)*budget t k l*(J.card:ℝ) ∧
    (∀ p∈J,Realized t u h d r w n p) ∧ Shared t n k l J

theorem common_windows (b : ℕ) : ∀ᶠ t : ℕ in atTop, ∀ u h d r : ℕ,
    16*t ≤ u → u+h ≤ 17*t → (t:ℝ) ≤ h*(log t)^b →
    1 ≤ d → (d:ℝ) ≤ (log t)^b → r.Coprime d →
    ∀ w : ℕ, (log t)^(2*b+12) ≤ w → w ≤ t →
    ∃ R ⊆ Ioc (2*u) (2*u+2*h), (t:ℝ) ≤ (log t)^(4*b+15)*(R.card:ℝ) ∧
      ∀ n∈R, 262144 ≤ n ∧ Even n ∧ n ≡ 2*r [MOD d] ∧
        ∀ k l : ℕ, 0 < k → 0 < l → budget t k l ≤ 100*t → Cluster t u h d r w n k l b := by
  filter_upwards [windows b,large_eventually,eventually_ge_atTop 48]
    with t hw₀ hl ht u h d r hu hu' hh hd hd' hc w hw hw'
  obtain ⟨R,hR,hr,H⟩ := hw₀ u h d r hu hu' hh hd hd' hc w hw hw'
  refine ⟨R,hR,hr,?_⟩
  intro n hn
  obtain ⟨h₁,h₂,h₃,P,hp,hP⟩ := H n hn
  have h₄ := mem_Ioc.mp (hR hn)
  refine ⟨h₁,h₂,h₃,?_⟩
  intro k l hk hx hz
  obtain ⟨J,hj,hK,hJ⟩ := selection hl ht (by omega : n ≤ 34*t) hP hk hx hz
  refine ⟨J,?_,fun _ hi => hP _ (hj hi),hJ⟩
  rw [mul_assoc]
  exact hp.trans (mul_le_mul_of_nonneg_left hK (pow_nonneg (log_natCast_nonneg _) _))

lemma budget_small (k l : ℕ) :
    ∀ᶠ t : ℕ in atTop,budget t k l ≤ 100*t := by
  filter_upwards [Twin.slow ((9*2)*(l*(k+1)))] with t ht
  rw [pow_mul,pow_mul (log t) 9 2] at ht
  unfold budget
  linarith only [ht,Nat.cast_nonneg (α:=ℝ) t]
end
end Barycenter.NearFour
#print axioms Barycenter.NearFour.rejects_size
#print axioms Barycenter.NearFour.taint_size
#print axioms Barycenter.NearFour.joint
#print axioms Barycenter.NearFour.seats_estimate
#print axioms Barycenter.NearFour.selection
#print axioms Barycenter.NearFour.common_windows
#print axioms Barycenter.NearFour.budget_small
