-- Two genuine primes for all but a sparse set in each row. Partial result.
-- Window.lean extends Apache 2.0 upstream ANT, see antsrc/LICENSE.
import Mathlib
import Window

-- Threshold

namespace Barycenter

def Mid (n p : ℕ) : Prop := n ≤ 4*p ∧ 4*p ≤ 3*n

def Pair (n p : ℕ) : Prop := p < n ∧ Nat.Prime p ∧ Nat.Prime (n-p)

def Child (n e p : ℕ) : Prop :=
  let m := 2*n + 2*e
  ∃ q r, Pair m q ∧ Pair m r ∧ q ≠ r ∧ Mid m q ∧ Nat.dist (q+r) (4*p+2*e) ≤ 6

def Claim : Prop :=
  ∀ n : ℕ, 262144 ≤ n → Even n → ∀ e : ℕ, e ≤ 1 →
    ∀ p : ℕ, Pair n p → Mid n p → Child n e p

lemma pair_flip {n p : ℕ} (h : Pair n p) : Pair n (n-p) := by
  obtain ⟨hl, hp, hn⟩ := h
  have := hp.two_le
  exact ⟨by omega, hn, by rwa [Nat.sub_sub_self hl.le]⟩

lemma mid_flip {n p : ℕ} (h : Mid n p) : Mid n (n-p) := by
  unfold Mid at *
  omega

lemma child_flip {n p e : ℕ} (hp : p ≤ n) (h : Child n e p) : Child n e (n-p) := by
  obtain ⟨q,r,hq,hr,hne,hc,hd⟩ := h
  refine ⟨_,_,pair_flip hq,pair_flip hr,?_,mid_flip hc,?_⟩
  · have := hq.1
    have := hr.1
    omega
  · have hq' := hq.1
    have hr' := hr.1
    unfold Nat.dist at *
    omega

lemma reduce_half : Claim ↔
    ∀ n : ℕ, 262144 ≤ n → Even n → ∀ e : ℕ, e ≤ 1 →
      ∀ p : ℕ, Pair n p → Mid n p → 2*p ≤ n → Child n e p := by
  constructor
  · exact fun h n hn he e he' p hp hm _ => h n hn he e he' p hp hm
  intro h n hn he e he' p hp hm
  by_cases hle : 2*p ≤ n
  · exact h n hn he e he' p hp hm hle
  have h' := child_flip (Nat.sub_le n p) (h n hn he e he' _ (pair_flip hp) (mid_flip hm) (by omega))
  rwa [Nat.sub_sub_self hp.1.le] at h'

lemma pair_odd {m q : ℕ} (hm : 6 ≤ m) (he : Even m) (hq : Pair m q) :
    q % 2 = 1 := by
  rw [Nat.even_iff] at he
  rcases hq.2.1.eq_two_or_odd with h | h
  · rcases hq.2.2.eq_two_or_odd with h' | h' <;> omega
  exact h

lemma shifts {n e p q r : ℕ} (hn : 262144 ≤ n)
    (hq : Pair (2*n+2*e) q) (hr : Pair (2*n+2*e) r) :
    Nat.dist (q+r) (4*p+2*e) ≤ 6 ↔
    ∃ j : ℕ, j ≤ 6 ∧ q+r+6 = 4*p+2*e+2*j := by
  have he : Even (2*n+2*e) := Nat.even_iff.mpr (by omega)
  have := pair_odd (by omega) he hq
  have := pair_odd (by omega) he hr
  unfold Nat.dist
  constructor
  · intro h
    exact ⟨(q+r+6-(4*p+2*e))/2, by omega, by omega⟩
  · rintro ⟨j,hj,h⟩
    omega

def Central (n : ℕ) : Prop := ∃ p, Pair n p ∧ Mid n p

theorem descent (h : Claim)
    (base : ∀ n : ℕ, 262144 ≤ n → n < 524288 → Even n → Central n) :
    ∀ n : ℕ, 262144 ≤ n → Even n → Central n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn he
    by_cases small : n < 524288
    · exact base n hn small he
    have hev := Nat.even_iff.mp he
    let a := 2*(n/4)
    let e := n/2%2
    have ae : Even a := Nat.even_iff.mpr (by unfold a; omega)
    have an : 262144 ≤ a := by unfold a; omega
    obtain ⟨p,hp,hc⟩ := ih a (by unfold a; omega) an ae
    obtain ⟨q,_,hq,_,_,hm,_⟩ := h a an ae e (by unfold e; omega) p hp hc
    have eq : n = 2*a+2*e := by unfold a e; omega
    rw [eq]
    exact ⟨q,hq,hm⟩



def Avoid (a b l x : ℕ) : Prop :=
  a % l ≠ x % l ∧ b % l ≠ x % l ∧ (a+x) % l ≠ 0 ∧ (b+x) % l ≠ 0

lemma avoidLarge (a b l : ℕ) (hl : 5 ≤ l) : ∃ x, Avoid a b l x := by
  let bad : Finset ℕ := {a % l, b % l, (l-a%l)%l, (l-b%l)%l}
  have bound : bad.card < (Finset.range l).card := by
    rw [Finset.card_range]
    unfold bad
    have h₁ := Finset.card_insert_le (a%l) ({b%l,(l-a%l)%l,(l-b%l)%l} : Finset ℕ)
    have h₂ := Finset.card_insert_le (b%l) ({(l-a%l)%l,(l-b%l)%l} : Finset ℕ)
    have h₃ := Finset.card_insert_le ((l-a%l)%l) ({(l-b%l)%l} : Finset ℕ)
    rw [Finset.card_singleton] at h₃
    omega
  obtain ⟨x,hx,good⟩ := Finset.exists_mem_notMem_of_card_lt_card bound
  rw [Finset.mem_range] at hx
  simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at good
  have neg (c : ℕ) (hc : x ≠ (l-c%l)%l) : (c+x)%l ≠ 0 := by
    intro hz
    have h : c+x ≡ c+(l-c%l) [MOD l] := by
      have hh : c+(l-c%l) ≡ 0 [MOD l] := by
        have hle := Nat.mod_lt c (by omega : 0 < l)
        have h' := (Nat.mod_modEq c l).add (Nat.ModEq.refl (l-c%l))
        rw [Nat.add_sub_of_le hle.le] at h'
        exact h'.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
      exact (show c+x ≡ 0 [MOD l] from hz.trans (Nat.zero_mod _).symm).trans hh.symm
    have hh := Nat.ModEq.add_left_cancel (Nat.ModEq.refl c) h
    exact hc ((Nat.mod_eq_of_lt hx).symm.trans hh)
  exact ⟨x, by rw [Nat.mod_eq_of_lt hx]; exact Ne.symm good.1,
    by rw [Nat.mod_eq_of_lt hx]; exact Ne.symm good.2.1,
    neg a good.2.2.1, neg b good.2.2.2⟩

lemma local_solution {a b l : ℕ} (h2 : a%2=b%2) (h3 : a%3=b%3)
    (hl : Nat.Prime l) : ∃ x, Avoid a b l x := by
  by_cases h : l = 2
  · subst l
    by_cases h' : a%2 = 0
    · exact ⟨1, by unfold Avoid; omega⟩
    · exact ⟨0, by unfold Avoid; omega⟩
  by_cases h' : l = 3
  · subst l
    by_cases h'' : a%3 = 0
    · exact ⟨1, by unfold Avoid; omega⟩
    · exact ⟨0, by unfold Avoid; omega⟩
  have := hl.two_le
  have hf : l ≠ 4 := by intro hf; subst l; norm_num at hl
  exact avoidLarge a b l (by omega)

lemma crt_offset {a b : ℕ} (h2 : a%2=b%2) (h3 : a%3=b%3)
    (S : Finset ℕ) (hs : ∀ l ∈ S, Nat.Prime l) :
    ∃ x : ℕ, (∏ l ∈ S, l) ≤ x ∧ x < 2*(∏ l ∈ S, l) ∧ ∀ l ∈ S, Avoid a b l x := by
  have loc : ∀ l : ℕ, ∃ x, l ∈ S → Avoid a b l x := by
    intro l
    by_cases h : l ∈ S
    · obtain ⟨x,hx⟩ := local_solution h2 h3 (hs l h)
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose v hv using loc
  have nz : ∀ l ∈ S, id l ≠ 0 := fun l hl => (hs l hl).ne_zero
  have pp : Set.Pairwise (↑S : Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun i hi j hj hij => (Nat.coprime_primes (hs i hi) (hs j hj)).mpr hij
  let y := Nat.chineseRemainderOfFinset v id S nz pp
  let w := ∏ l ∈ S, l
  have hy : (y : ℕ) < w := Nat.chineseRemainderOfFinset_lt_prod v id nz pp
  refine ⟨y.val+w, Nat.le_add_left _ _, by change y.val+w < 2*w; omega, ?_⟩
  intro l hl
  have hw : l ∣ w := Finset.dvd_prod_of_mem id hl
  have eq : y.val+w ≡ v l [MOD l] := by
    simpa using (show y.val ≡ v l [MOD l] from y.property l hl).add
      (Nat.modEq_zero_iff_dvd.mpr hw)
  have ha := (Nat.ModEq.refl a).add eq
  have hb := (Nat.ModEq.refl b).add eq
  unfold Nat.ModEq at ha hb eq
  unfold Avoid
  rw [ha,hb,eq]
  exact hv l hl

def Rough (S : Finset ℕ) (u : ℕ) : Prop := 1 < u ∧ ∀ l ∈ S, ¬ l ∣ u

lemma rough_sub {a x : ℕ} {S : Finset ℕ} (h : x+1 < a)
    (hx : ∀ l ∈ S, a%l ≠ x%l) : Rough S (a-x) := by
  refine ⟨by omega, ?_⟩
  intro l hl hd
  have eq := (Nat.modEq_zero_iff_dvd.mpr hd).add (Nat.ModEq.refl x)
  rw [Nat.sub_add_cancel (by omega),zero_add] at eq
  exact hx l hl eq

lemma rough_add {a x : ℕ} {S : Finset ℕ} (h : x+1 < a)
    (hx : ∀ l ∈ S, (a+x)%l ≠ 0) : Rough S (a+x) :=
  ⟨by omega, fun l hl hd => hx l hl (Nat.mod_eq_zero_of_dvd hd)⟩

def SievedChild (S : Finset ℕ) (n e p : ℕ) : Prop :=
  let m := 2*n+2*e
  ∃ q r : ℕ, q < m ∧ r < m ∧ q ≠ r ∧ Mid m q ∧ Nat.dist (q+r) (4*p+2*e) ≤ 2 ∧
    Rough S q ∧ Rough S (m-q) ∧ Rough S r ∧ Rough S (m-r)

theorem sieve {n e p : ℕ} (hn : 262144 ≤ n) (hm : Mid n p)
    (S : Finset ℕ) (hs : ∀ l ∈ S, Nat.Prime l) (hw : 4*(∏ l ∈ S, l)+4 ≤ n) :
    SievedChild S n e p := by
  unfold Mid at hm
  let m := 2*n+2*e
  let a := 2*p+e+1-((2*p+e+1+m)%3)
  let b := m-a
  have ha : 2*p+e ≤ a+1 ∧ a ≤ 2*p+e+1 := by unfold a; omega
  have hab : a+b=m := by unfold b m; omega
  have h2 : a%2=b%2 := by unfold m at hab; omega
  have h3 : a%3=b%3 := by unfold a at hab ⊢; omega
  obtain ⟨x,hx,hx',good⟩ := crt_offset h2 h3 S hs
  have hx0 : 0 < x := by omega
  have ha' : x+1 < a := by omega
  have hb' : x+1 < b := by unfold m at hab; omega
  have ap := rough_add (S := S) ha' (fun l hl => (good l hl).2.2.1)
  have bp := rough_add (S := S) hb' (fun l hl => (good l hl).2.2.2)
  have am := rough_sub (S := S) ha' (fun l hl => (good l hl).1)
  have bm := rough_sub (S := S) hb' (fun l hl => (good l hl).2.1)
  unfold m at hab
  have eqp : 2*n+2*e-(a+x) = b-x := by omega
  have eqm : 2*n+2*e-(a-x) = b+x := by omega
  by_cases hab' : a ≤ b
  · exact ⟨a+x,a-x,by omega,by omega,by omega,by unfold Mid; omega,
      by unfold Nat.dist; omega, ap, by rwa [eqp], am, by rwa [eqm]⟩
  · exact ⟨a-x,a+x,by omega,by omega,by omega,by unfold Mid; omega,
      by unfold Nat.dist; omega, am, by rwa [eqm], ap, by rwa [eqp]⟩


end Barycenter
namespace Barycenter.Sifting
open Finset
set_option maxHeartbeats 1300000

def Pool (N d r : ℕ) (B : ℕ → Finset ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range N).filter (fun x => x ≡ r [MOD d] ∧ ∀ l ∈ S, x%l ∉ B l)

def join (d l r b : ℕ) (co : d.Coprime l) : ℕ :=
  (Nat.chineseRemainder co r b).val

lemma subpool {N d r l b : ℕ} (co : d.Coprime l) (hb : b < l)
    (B : ℕ → Finset ℕ) (S : Finset ℕ) :
    (Pool N d r B S).filter (fun x => x%l = b) =
      Pool N (d*l) (join d l r b co) B S := by
  ext x
  have hd : join d l r b co ≡ r [MOD d] := (Nat.chineseRemainder co r b).property.1
  have hl : join d l r b co ≡ b [MOD l] := (Nat.chineseRemainder co r b).property.2
  simp only [Pool,mem_filter,← Nat.modEq_and_modEq_iff_modEq_mul co]
  have hl' : join d l r b co % l = b := Eq.trans hl (Nat.mod_eq_of_lt hb)
  unfold Nat.ModEq at hd ⊢
  rw [hd,hl']
  tauto

lemma split_pool (N d r l : ℕ) (co : d.Coprime l) (B : ℕ → Finset ℕ)
    (hb : ∀ b ∈ B l, b < l) (S : Finset ℕ) :
    (Pool N d r B (insert l S)).card +
      ∑ b ∈ B l, (Pool N (d*l) (join d l r b co) B S).card = (Pool N d r B S).card := by
  have eq : Pool N d r B (insert l S) =
      (Pool N d r B S).filter (fun x => x%l ∉ B l) := by
    ext x
    simp only [Pool,mem_filter,forall_mem_insert]
    tauto
  rw [eq,add_comm]
  have ef : (∑ b ∈ B l, (Pool N (d*l) (join d l r b co) B S).card) =
      ((Pool N d r B S).filter (fun x => x%l ∈ B l)).card := by
    rw [← sum_card_fiberwise_eq_card_filter _ (B l) (fun x => x%l)]
    exact sum_congr rfl fun b hb' => congrArg card (subpool co (hb b hb') B S).symm
  rw [ef]
  exact card_filter_add_card_filter_not _

def mainTerm (N d : ℕ) (B : ℕ → Finset ℕ) (S : Finset ℕ) : ℚ :=
  (N : ℚ)/d * ∏ l ∈ S, (1 - ((B l).card : ℚ)/l)

def budget (B : ℕ → Finset ℕ) (S : Finset ℕ) : ℚ :=
  ∏ l ∈ S, (1 + ((B l).card : ℚ))

lemma base_error (N d r : ℕ) (hd : 0 < d) (B : ℕ → Finset ℕ) :
    |((Pool N d r B ∅).card : ℚ) - (N : ℚ)/d| ≤ 1 := by
  have eq : Pool N d r B ∅ = (range N).filter (fun x => x ≡ r [MOD d]) := by
    ext; simp [Pool]
  rw [eq,← Nat.count_eq_card_filter_range,Nat.count_modEq_card N hd r]
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have h₁ : ((N/d : ℕ) : ℚ) ≤ (N : ℚ)/d := by
    rw [le_div_iff₀ hd',mul_comm]
    exact_mod_cast Nat.mul_div_le N d
  have h₂ : (N : ℚ)/d < ((N/d : ℕ) : ℚ)+1 := by
    rw [div_lt_iff₀ hd',mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ N hd
  rw [abs_le]
  split <;> push_cast <;> constructor <;> linarith


end Barycenter.Sifting
namespace Barycenter.Sifting
open Finset
set_option maxHeartbeats 1500000
abbrev err (B : ℕ → Finset ℕ) (S : Finset ℕ) (N d r : ℕ) : ℚ :=
  ((Pool N d r B S).card : ℚ) - mainTerm N d B S

def Ok (B : ℕ → Finset ℕ) (S : Finset ℕ) : Prop :=
  ∀ l ∈ S, Nat.Prime l ∧ (∀ b ∈ B l, b < l) ∧ (B l).card < l

def Controlled (B : ℕ → Finset ℕ) (S : Finset ℕ) (C L : ℕ) : Prop :=
  ∀ k N d r : ℕ, 0 < d → (∀ l ∈ S, d.Coprime l) → d*C*L^k ≤ N →
  (4:ℚ)^k ≤ mainTerm N d B S ∧ (4:ℚ)^k * |err B S N d r| ≤ mainTerm N d B S

lemma control_empty (B : ℕ → Finset ℕ) : Controlled B ∅ 1 4 := by
  intro k N d r hd _ hN
  have h : (4:ℚ)^k ≤ (N:ℚ)/d := by
    rw [le_div_iff₀ (by exact_mod_cast hd : (0:ℚ) < d),mul_comm]
    exact_mod_cast (show d*4^k ≤ N by simpa using hN)
  simp only [mainTerm,prod_empty,mul_one,err]
  refine ⟨h,?_⟩
  exact (mul_le_of_le_one_right (by positivity) (base_error N d r hd B)).trans h

lemma control_mono {B : ℕ → Finset ℕ} {S : Finset ℕ} {C L C' L' : ℕ}
    (h : Controlled B S C L) (hC : C ≤ C') (hL : L ≤ L') : Controlled B S C' L' := by
  intro k N d r hd co hn
  apply h k N d r hd co
  exact le_trans (by gcongr) hn



end Barycenter.Sifting
namespace Barycenter.Sifting
open Finset Real
set_option maxHeartbeats 1500000

lemma log_progress {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (b-a)/(b*log b) ≤ log (log b) - log (log a) := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hla := log_pos ha
  have hlb := log_pos (ha.trans_le hab)
  have h₁ := Real.log_le_sub_one_of_pos (div_pos ha' hb')
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hla hlb)
  rw [Real.log_div ha'.ne' hb'.ne'] at h₁
  rw [Real.log_div hla.ne' hlb.ne'] at h₂
  rw [show (b-a)/(b*log b)=(b-a)/b/log b by ring]
  have h₃ : (b-a)/b ≤ log b-log a := by
    rw [sub_div,div_self hb'.ne']
    linarith
  apply (div_le_div_of_nonneg_right h₃ hlb.le).trans
  rw [sub_div,div_self hlb.ne']
  linarith

noncomputable def allowance (a b mass : ℝ) : ℝ :=
  log 4 * (1/log a + log (log b) - log (log a)) +
    (mass-log 4*b)/(b*log b)

lemma advance {a b c mass : ℝ} (hb : 1 < b) (hbc : b ≤ c) (hm : mass ≤ log 4*b) :
    allowance a b mass ≤ allowance a c mass := by
  have hb' : 0 < b := by linarith
  have hc' : 0 < c := by linarith
  have hlb := log_pos hb
  have hl := Real.log_le_log hb' hbc
  have h₁ : (mass-log 4*b)/(b*log b) ≤ (mass-log 4*b)/(c*log c) := by
    rw [div_le_div_iff₀ (by positivity) (by have := log_pos (hb.trans_le hbc); positivity)]
    exact mul_le_mul_of_nonpos_left (mul_le_mul hbc hl hlb.le hc'.le) (sub_nonpos.mpr hm)
  have h₂ := mul_le_mul_of_nonneg_left (log_progress hb hbc) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))
  unfold allowance
  rw [← mul_div_assoc] at h₂
  rw [show (mass-log 4*c)/(c*log c) =
    (mass-log 4*b)/(c*log c) - log 4*(c-b)/(c*log c) by ring]
  linarith

lemma theta_bound (T : Finset ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ l ∈ T, Nat.Prime l) (hu : ∀ l ∈ T, (l:ℝ) ≤ b) :
    ∑ l ∈ T, log (l:ℝ) ≤ log 4*b := by
  apply le_trans _ (Chebyshev.theta_le_log4_mul_x hb)
  rw [Chebyshev.theta_eq_sum_primesLE]
  apply sum_le_sum_of_subset_of_nonneg
  · intro l hl
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hu l hl),hs l hl⟩
  · intro l hl _
    exact log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hl).2.one_lt.le)

lemma abel (T : Finset ℕ) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hs : ∀ l ∈ T, Nat.Prime l) (hl : ∀ l ∈ T, a ≤ (l:ℝ)) (hu : ∀ l ∈ T, (l:ℝ) ≤ b) :
    ∑ l ∈ T, (1:ℝ)/l ≤ allowance a b (∑ l ∈ T, log (l:ℝ)) := by
  induction T using Finset.induction_on_max generalizing b with
  | empty =>
    simp only [sum_empty]
    refine le_trans ?_ (advance ha hab (show 0 ≤ log 4*a from
      mul_nonneg (log_nonneg (by norm_num)) (by linarith)))
    have := log_pos ha
    have : 0 < a := by linarith
    unfold allowance
    field_simp
    linarith
  | insert l T hlt ih =>
    have hn : l ∉ T := fun h => (lt_irrefl _) (hlt l h)
    have h₁ := hl l (mem_insert_self _ _)
    have h₂ := hu l (mem_insert_self _ _)
    have h₃ := ha.trans_le h₁
    have h₄ : ∀ i ∈ insert l T, (i:ℝ) ≤ l := by
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact le_rfl
      exact_mod_cast (hlt i h).le
    specialize ih h₁ (fun i hi => hs i (mem_insert_of_mem hi))
      (fun i hi => hl i (mem_insert_of_mem hi)) (fun i hi => h₄ i (mem_insert_of_mem hi))
    refine le_trans ?_ (advance h₃ h₂ (theta_bound _ (by linarith) hs h₄))
    rw [sum_insert hn,sum_insert hn]
    have h₅ : 0 < (l:ℝ) := by linarith
    have h₆ := log_pos h₃
    refine le_trans (add_le_add_right ih _) ?_
    unfold allowance
    apply le_of_eq
    field_simp
    ring

lemma high_harmonic {N : ℕ} (hN : 64 < N) (T : Finset ℕ)
    (hs : ∀ l ∈ T, Nat.Prime l) (hlo : ∀ l ∈ T, N.sqrt < l) (hhi : ∀ l ∈ T, l ≤ N)
    (h64 : ∀ l ∈ T, 64 < l) :
    ∑ l ∈ T, (1:ℚ)/l ≤ 13/10 := by
  let a := max 64 (Real.sqrt N)
  have hn : (64:ℝ) < N := by exact_mod_cast hN
  have ha : 64 ≤ a := le_max_left _ _
  have ha' : 1 < a := by linarith
  have han : a ≤ N := max_le hn.le (Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
  have ht := abel T ha' han hs (fun l h => max_le (by exact_mod_cast (h64 l h).le)
    (Real.sqrt_le_iff.mpr ⟨by positivity,by rw [sq]; exact_mod_cast (Nat.sqrt_lt.mp (hlo l h)).le⟩))
    (fun l h => by exact_mod_cast hhi l h)
  have hm := theta_bound T (show (0:ℝ) ≤ N by positivity) hs (fun l h => by exact_mod_cast hhi l h)
  have he : log (log (N:ℝ)) - log (log a) ≤ log 2 := by
    have h₁ : (N:ℝ) ≤ a^2 := by
      have hh : Real.sqrt N ≤ a := le_max_right _ _
      exact (Real.sqrt_le_iff.mp hh).2
    have h₂ := Real.log_le_log (by linarith) h₁
    rw [Real.log_pow] at h₂
    norm_num at h₂
    have hal := Real.log_pos ha'
    have h₃ := Real.log_le_log (log_pos (by linarith : 1 < (N:ℝ))) h₂
    rw [Real.log_mul (by norm_num) hal.ne'] at h₃
    linarith
  have hlg : 0 ≤ log 4 := log_nonneg (by norm_num)
  have h₀ : (0:ℝ) < log a := log_pos ha'
  have hu : log 4*(1/log a) ≤ 1/3 := by
    have h₁ := Real.log_le_log (by norm_num : (0:ℝ)<4^3) (by norm_num; exact ha : (4:ℝ)^3 ≤ a)
    rw [Real.log_pow] at h₁
    rw [← mul_div_assoc,mul_one,div_le_iff₀ h₀]
    norm_num at h₁
    linarith
  have hln : 0 < log (N:ℝ) := log_pos (by linarith)
  have hneg := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm)
    (show (0:ℝ) ≤ N * log (N:ℝ) by positivity)
  have sq : log 4 * log 2 ≤ 29/30 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    nlinarith [Real.log_two_lt_d9, Real.log_two_gt_d9]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  unfold allowance at ht
  linarith [mul_le_mul_of_nonneg_left he hlg]

end Barycenter.Sifting

namespace Barycenter.Sifting
open Finset
set_option maxHeartbeats 1300000

lemma err_insert {B : ℕ → Finset ℕ} {S : Finset ℕ} {N d r l k : ℕ}
    (hl : l ∉ S) (co : d.Coprime l) (hb : ∀ b ∈ B l, b < l)
    (R : ℚ) (bound : ∀ b : ℕ, (4:ℚ)^k * |err B S N (d*l) (join d l r b co)| ≤ R) :
    (4:ℚ)^(k+1) * |err B (insert l S) N d r| ≤
    (4:ℚ)^(k+1) * |err B S N d r| + 4*((B l).card : ℚ)*R := by
  let e := fun b => err B S N (d*l) (join d l r b co)
  have diff : mainTerm N d B S - mainTerm N d B (insert l S) =
      ((B l).card : ℚ) * mainTerm N (d*l) B S := by
    unfold mainTerm
    rw [prod_insert hl]
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have eq : err B (insert l S) N d r = err B S N d r - ∑ b ∈ B l, e b := by
    have step' := congrArg (Nat.cast : ℕ → ℚ) (split_pool N d r l co B hb S)
    push_cast at step'
    unfold e err
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← step']
    linarith
  have es : (4:ℚ)^k * |∑ b ∈ B l, e b| ≤ ((B l).card : ℚ) * R := by
    refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)) ?_
    rw [Finset.mul_sum]
    simpa [e] using sum_le_sum (s:=B l) (fun b _ => bound b)
  rw [eq,pow_succ]
  have h := mul_le_mul_of_nonneg_left (abs_sub (err B S N d r) (∑ b ∈ B l, e b))
    (by positivity : 0 ≤ (4:ℚ)^k * 4)
  linarith

def amp (B : ℕ → Finset ℕ) (T : Finset ℕ) : ℚ :=
  ∏ l ∈ T, (1 + 4*((B l).card : ℚ)/l)
def dens (B : ℕ → Finset ℕ) (T : Finset ℕ) : ℚ :=
  ∏ l ∈ T, (1 - ((B l).card : ℚ)/l)

lemma amp_ge (B : ℕ → Finset ℕ) (T : Finset ℕ) : 1 ≤ amp B T := by
  unfold amp
  exact one_le_prod₀ (by intro i hi; exact le_add_of_nonneg_right (by positivity))

lemma dens_bounds {B : ℕ → Finset ℕ} {T : Finset ℕ} (ok : Ok B T) :
    0 ≤ dens B T ∧ dens B T ≤ 1 := by
  have h (l : ℕ) (hl : l ∈ T) : 0 ≤ 1 - ((B l).card : ℚ)/l := by
    have hp := ok l hl
    rw [sub_nonneg,div_le_iff₀ (by exact_mod_cast hp.1.pos : (0:ℚ)<l),one_mul]
    exact_mod_cast hp.2.2.le
  exact ⟨prod_nonneg h,prod_le_one₀ h (by intro i hi; exact sub_le_self _ (by positivity))⟩

lemma fast_error {B : ℕ → Finset ℕ} {S T : Finset ℕ} {C L W : ℕ}
    (ctrl : Controlled B S C L) (ok : Ok B (S ∪ T)) (dis : Disjoint S T)
    (w : 0 < W) (large : 1 ≤ L) (bound : ∀ l ∈ T, l ≤ W)
    (N d r k : ℕ) (hd : 0 < d) (co : ∀ l ∈ S ∪ T, d.Coprime l)
    (hn : d*C*(L*W)^k ≤ N) :
    (4:ℚ)^k * |err B (S ∪ T) N d r| ≤ 2*mainTerm N d B S * amp B T := by
  induction T using Finset.induction_on generalizing k d r with
  | empty =>
    simp only [union_empty] at *
    have ln : L ≤ L*W := by simpa using Nat.mul_le_mul_left L (show 1 ≤ W from w)
    have h := ctrl k N d r hd co (le_trans (by gcongr) hn)
    simp only [amp,prod_empty,mul_one]
    linarith [abs_nonneg (err B S N d r),show 0 ≤ (4:ℚ)^k by positivity]
  | @insert l T hl ih =>
    have sub : S ∪ T ⊆ S ∪ insert l T := union_subset_union (Subset.refl _) (subset_insert _ _)
    have hp := ok l (mem_union_right _ (mem_insert_self _ _))
    have co' : ∀ i ∈ S ∪ T, d.Coprime i := fun i hi => co i (sub hi)
    have cp := co l (mem_union_right _ (mem_insert_self _ _))
    have nmem : l ∉ S ∪ T := by
      exact fun h => (mem_union.mp h).elim
        (fun hs => disjoint_left.mp dis hs (mem_insert_self _ _)) hl
    specialize ih (fun i hi => ok i (sub hi)) (Disjoint.mono_right (subset_insert _ _) dis)
      (fun i hi => bound i (mem_insert_of_mem hi))
    cases k with
    | zero =>
      have hc : ∀ i ∈ S, d.Coprime i := fun i hi => co i (mem_union_left _ hi)
      obtain ⟨hm,he⟩ := ctrl 0 N d r hd hc (by simpa using hn)
      have card : (Pool N d r B (S ∪ insert l T)).card ≤ (Pool N d r B S).card := by
        apply card_le_card
        intro x hx
        obtain ⟨hx,hm,hf⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx,hm,fun l hl => hf l (mem_union_left _ hl)⟩
      have hcard : ((Pool N d r B (S ∪ insert l T)).card : ℚ) ≤ (Pool N d r B S).card :=
        by exact_mod_cast card
      have hdens := dens_bounds (B:=B) (T:=insert l T) (fun i hi => ok i (mem_union_right _ hi))
      have main : mainTerm N d B (S ∪ insert l T) =
          mainTerm N d B S * dens B (insert l T) := by
        unfold mainTerm dens
        rw [prod_union dis,mul_assoc]
      simp only [pow_zero,one_mul,err] at he hm ⊢
      have h₀ : 0 ≤ mainTerm N d B S := by linarith
      have hlower : 0 ≤ mainTerm N d B (S ∪ insert l T) := main.symm ▸ mul_nonneg h₀ hdens.1
      have hupper : mainTerm N d B (S ∪ insert l T) ≤ mainTerm N d B S := by
        rw [main]; exact mul_le_of_le_one_right h₀ hdens.2
      have hge := le_mul_of_one_le_right (show 0 ≤ 2 * mainTerm N d B S by linarith)
        (amp_ge B (insert l T))
      rw [abs_le]
      constructor
      · linarith [Nat.cast_nonneg (α:=ℚ) (Pool N d r B (S ∪ insert l T)).card]
      · linarith [(le_abs_self (((Pool N d r B S).card:ℚ)-mainTerm N d B S))]
    | succ k =>
      have co'' : ∀ i ∈ S ∪ T, (d*l).Coprime i := by
        intro i hi
        exact Nat.coprime_mul_iff_left.mpr ⟨co' i hi,
          (Nat.coprime_primes hp.1 (ok i (sub hi)).1).mpr (by rintro rfl; contradiction)⟩
      have hn' : d*l*C*(L*W)^k ≤ N := by
        have le : l ≤ L*W := (bound l (mem_insert_self _ _)).trans
          (by simpa using Nat.mul_le_mul_right W large)
        calc
          _ ≤ d*(L*W)*C*(L*W)^k := by gcongr
          _ = d*C*(L*W)^(k+1) := by ring
          _ ≤ N := hn
      have e₁ := ih d r (k+1) hd co' hn
      rw [union_insert]
      refine (err_insert (r:=r) (k:=k) (N:=N) nmem cp hp.2.1
        (2*mainTerm N (d*l) B S * amp B T)
        (fun b => ih (d*l) _ k (mul_pos hd hp.1.pos) co'' hn')).trans ?_
      apply le_trans (add_le_add_left e₁ _)
      unfold mainTerm amp
      rw [prod_insert hl]
      push_cast
      simp only [div_eq_mul_inv,mul_inv_rev]
      exact le_of_eq (by ring)


lemma cost {B : ℕ → Finset ℕ} {T : Finset ℕ} {K : ℕ}
    (tiny : ∀ l ∈ T, ((B l).card : ℚ)/l ≤ 1/16)
    (weight : 15/2*(∑ l ∈ T, ((B l).card : ℚ)/l) + 1 ≤ 2*(K:ℚ)) :
    2 * amp B T ≤ 4^K * dens B T := by
  let f (i : ℕ) := ((B i).card : ℝ)/i
  have hf i : 0 ≤ f i := by unfold f; positivity
  have hs i (hi : i ∈ T) : f i ≤ 1/16 := by
    have := tiny i hi
    rw [← Rat.cast_le (K:=ℝ)] at this
    push_cast at this
    exact this
  have hstep (i : ℕ) (hi : i ∈ T) :
      1+4*f i ≤ Real.exp (5*f i) * (1-f i) := by
    have h := hs i hi
    have h₀ := hf i
    have e := Real.add_one_le_exp (5/2*f i)
    have h₂ : (1+5/2*f i)^2 ≤ Real.exp (5*f i) := by
      rw [show 5*f i = 5/2*f i + 5/2*f i by ring,Real.exp_add, sq, add_comm 1]
      exact mul_self_le_mul_self (by linarith) e
    have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 1-f i by linarith)
    nlinarith [mul_nonneg (sq_nonneg (f i)) (show 0 ≤ 1-5*f i by linarith)]
  have hprod := prod_le_prod₀ (s:=T) (fun i _ => by have := hf i; linarith) hstep
  rw [prod_mul_distrib,← Real.exp_sum,← mul_sum] at hprod
  have hlog : 2*Real.exp (5*∑ i ∈ T,f i) ≤ (4:ℝ)^K := by
    have hw : 15/2*(∑ i ∈ T,f i)+1 ≤ 2*(K:ℝ) := by
      rw [← Rat.cast_le (K:=ℝ)] at weight
      push_cast at weight
      exact weight
    have ht : 0 ≤ ∑ i ∈ T, f i := sum_nonneg (fun i _ => hf i)
    have hl : 2/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hn : (1:ℝ) ≤ 2*K := by linarith
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by norm_num)
      (Real.exp_pos _).ne',Real.log_exp,Real.log_pow,show Real.log 4 = 2*Real.log 2 by rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]; ring]
    nlinarith
  have hd : 0 ≤ ∏ i ∈ T, (1-f i) := prod_nonneg (fun i hi => by linarith [hs i hi])
  have result : 2*(∏ i ∈ T, (1+4*f i)) ≤ (4:ℝ)^K * ∏ i ∈ T, (1-f i) := by
    refine le_trans (mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ) ≤ 2)) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hlog hd
  rw [← Rat.cast_le (K:=ℝ)]
  unfold amp dens
  push_cast
  simpa only [f,← mul_div_assoc] using result

theorem fast_block {B : ℕ → Finset ℕ} {S T : Finset ℕ} {C L W K : ℕ}
    (ctrl : Controlled B S C L) (ok : Ok B (S ∪ T)) (dis : Disjoint S T)
    (w : 0 < W) (large : 1 ≤ L) (bound : ∀ l ∈ T, l ≤ W)
    (hc : 2 * amp B T ≤ 4^K * dens B T) :
    Controlled B (S ∪ T) (C*(L*W)^K) (L*W) := by
  intro k N d r hd co hn
  have hn' : d*C*(L*W)^(k+K) ≤ N := by
    rw [pow_add]
    apply le_trans _ hn
    exact le_of_eq (by ring)
  have he := fast_error ctrl ok dis w large bound N d r (k+K) hd co hn'
  have hm := (ctrl (k+K) N d r hd (fun i hi => co i (mem_union_left _ hi)) (by
    have : L ≤ L*W := by simpa using Nat.mul_le_mul_left L (show 1 ≤ W from w)
    exact le_trans (by gcongr) hn')).1
  have main : mainTerm N d B (S ∪ T) = mainTerm N d B S * dens B T := by
    unfold mainTerm dens; rw [prod_union dis,mul_assoc]
  have hdens := (dens_bounds (B:=B) (T:=T) (fun i hi => ok i (mem_union_right _ hi))).1
  have hc' : 1 ≤ 4^K * dens B T := by linarith [amp_ge B T]
  have hpos : 0 ≤ mainTerm N d B S := le_trans (by positivity) hm
  rw [main]
  constructor
  · calc
      _ ≤ (4:ℚ)^k * (4^K * dens B T) := le_mul_of_one_le_right (by positivity) hc'
      _ = (4:ℚ)^(k+K) * dens B T := by rw [pow_add,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hm hdens
  · apply le_of_mul_le_mul_left _ (show (0:ℚ)<4^K by positivity)
    rw [pow_add] at he
    have h := mul_le_mul_of_nonneg_left hc hpos
    linarith


theorem discrepancy (N : ℕ) (B : ℕ → Finset ℕ) (S : Finset ℕ)
    (hs : ∀ l ∈ S, Nat.Prime l) (hb : ∀ l ∈ S, ∀ b ∈ B l, b < l)
    (d r : ℕ) (hd : 0 < d) (hc : ∀ l ∈ S, d.Coprime l) :
    |((Pool N d r B S).card : ℚ) - mainTerm N d B S| ≤ budget B S := by
  induction S using Finset.induction_on generalizing d r with
  | empty => simpa [mainTerm,budget] using base_error N d r hd B
  | @insert l S hl ih =>
    have hprime := hs l (mem_insert_self _ _)
    have co := hc l (mem_insert_self _ _)
    have step := split_pool N d r l co B (hb l (mem_insert_self _ _)) S
    have ih₀ := ih (fun i hi => hs i (mem_insert_of_mem hi))
      (fun i hi => hb i (mem_insert_of_mem hi))
    have ih₁ := ih₀ d r hd (fun i hi => hc i (mem_insert_of_mem hi))
    let error := fun b => ((Pool N (d*l) (join d l r b co) B S).card : ℚ) - mainTerm N (d*l) B S
    have ih₂ (b : ℕ) : |error b| ≤ budget B S := by
      apply ih₀ (d*l) _ (mul_pos hd hprime.pos)
      intro i hi
      have hh : i ∈ insert l S := mem_insert_of_mem hi
      exact Nat.coprime_mul_iff_left.mpr ⟨hc i hh,
        (Nat.coprime_primes hprime (hs i hh)).mpr (by rintro rfl; contradiction)⟩
    have es : |∑ b ∈ B l, error b| ≤ ((B l).card : ℚ) * budget B S := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simpa using sum_le_sum (s:=B l) (fun b _ => ih₂ b)
    have e₁ : ((Pool N d r B (insert l S)).card : ℚ) - mainTerm N d B (insert l S) =
        (((Pool N d r B S).card : ℚ) - mainTerm N d B S) - ∑ b ∈ B l, error b := by
      have step' := congrArg (Nat.cast : ℕ → ℚ) step
      push_cast at step'
      unfold error mainTerm
      rw [prod_insert hl,sum_sub_distrib,sum_const,nsmul_eq_mul,← step']
      push_cast
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [e₁,budget,prod_insert hl]
    refine (abs_sub _ _).trans ?_
    unfold budget at ih₁ es
    linarith







lemma short_control {B : ℕ → Finset ℕ} {S : Finset ℕ} {z : ℕ} (hz : 2 ≤ z)
    (ok : Ok B S) (hi : ∀ l ∈ S, l ≤ z) (tiny : ∀ l ∈ S, l ≤ 64) :
    Controlled B S (z^36) 4 := by
  intro k N d r hd co hn
  have hc : S.card ≤ 18 := by
    refine le_trans (card_le_card (show S ⊆ Nat.primesLE 64 from
      fun l hl => Nat.mem_primesLE.mpr ⟨tiny l hl,(ok l hl).1⟩)) ?_
    decide
  have hl : (1:ℚ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have hp : (0:ℚ) < z := by linarith
  have hb : budget B S ≤ (z:ℚ)^18 := by
    unfold budget
    apply le_trans _ (pow_le_pow_right₀ hl hc)
    rw [← prod_const]
    apply prod_le_prod₀ (by intros; positivity)
    intro l h
    exact_mod_cast (show 1+(B l).card ≤ z by have := (ok l h).2.2; have := hi l h; omega)
  have hM : 1 ≤ (z:ℚ)^18 * dens B S := by
    have hg : 1 ≤ (z:ℚ)^S.card * dens B S := by
      unfold dens
      rw [← prod_const,← prod_mul_distrib]
      apply one_le_prod₀
      intro l h
      have lh : (0:ℚ) < l := by exact_mod_cast (ok l h).1.pos
      have lc : ((B l).card : ℚ)+1 ≤ l := by exact_mod_cast (ok l h).2.2
      have lz : (l:ℚ) ≤ z := by exact_mod_cast hi l h
      have hm : 1 ≤ (l:ℚ)*(1-((B l).card : ℚ)/l) := by
        field_simp
        linarith
      refine hm.trans (mul_le_mul_of_nonneg_right lz ?_)
      rw [sub_nonneg,div_le_iff₀ lh,one_mul]
      linarith
    exact hg.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl hc) (dens_bounds ok).1)
  have hN : (z:ℚ)^36*4^k ≤ (N:ℚ)/d := by
    rw [le_div_iff₀ (by exact_mod_cast hd : (0:ℚ)<d),mul_comm,← mul_assoc]
    exact_mod_cast hn
  have hmain : (4:ℚ)^k * z^18 ≤ mainTerm N d B S := by
    change (4:ℚ)^k * z^18 ≤ (N:ℚ)/d * dens B S
    calc
      _ ≤ ((4:ℚ)^k*z^18)*(z^18*dens B S) := le_mul_of_one_le_right (by positivity) hM
      _ = ((z:ℚ)^36*4^k)*dens B S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hN (dens_bounds ok).1
  have he := discrepancy N B S (fun l h => (ok l h).1) (fun l h => (ok l h).2.1) d r hd co
  exact ⟨le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)) hmain,
    le_trans (mul_le_mul_of_nonneg_left (he.trans hb) (by positivity)) hmain⟩

theorem full_control (B : ℕ → Finset ℕ) (z : ℕ) (S : Finset ℕ) (hz : 2 ≤ z)
    (ok : Ok B S) (hi : ∀ l ∈ S, l ≤ z) (four : ∀ l ∈ S, (B l).card ≤ 4) :
    Controlled B S (z^80) (z^2) := by
  induction z using Nat.strong_induction_on generalizing S with
  | ind z ih =>
    by_cases small : z ≤ 64
    · exact control_mono (short_control hz ok hi (fun l h => (hi l h).trans small))
        (Nat.pow_le_pow_right (by omega) (by decide)) (by nlinarith)
    have hs : 2 ≤ z.sqrt := Nat.le_sqrt.mpr (by omega)
    have hsq : z.sqrt ^ 2 ≤ z := by rw [sq]; exact Nat.sqrt_le z
    let P := S.filter (fun l => l ≤ max 64 z.sqrt)
    let T := S \ P
    have hP : P ⊆ S := filter_subset _ _
    have hT : T ⊆ S := sdiff_subset
    have eq : P ∪ T = S := union_sdiff_of_subset hP
    have ht (l : ℕ) (hl : l ∈ T) : max 64 z.sqrt < l := by
      have hh := (mem_sdiff.mp hl)
      exact lt_of_not_ge (fun h => hh.2 (mem_filter.mpr ⟨hh.1,h⟩))
    have ih' : Controlled B P (z^40) z := by
      have htop : ∀ l ∈ P, l ≤ max 64 z.sqrt := fun l h => (mem_filter.mp h).2
      have hgood : Ok B P := fun l h => ok l (hP h)
      by_cases sh : z.sqrt ≤ 64
      · simp only [max_eq_left sh] at htop
        exact control_mono (short_control hz hgood (fun l h => hi l (hP h)) htop)
          (Nat.pow_le_pow_right (by omega) (by decide)) (by omega)
      simp only [max_eq_right (not_le.mp sh).le] at htop
      have h := ih z.sqrt (Nat.sqrt_lt_self (by omega)) P hs hgood htop (fun i h => four i (hP h))
      exact control_mono h (by rw [show 80=2*40 by decide,pow_mul]; gcongr) hsq
    have lo (l : ℕ) (hl : l ∈ T) : 64 < l := (le_max_left _ _).trans_lt (ht l hl)
    have bound : ∀ l ∈ T, l ≤ z := fun l h => hi l (hT h)
    have tiny (l : ℕ) (h : l ∈ T) : ((B l).card : ℚ)/l ≤ 1/16 := by
      have h₁ : (64:ℚ) < l := by exact_mod_cast lo l h
      have h₂ : ((B l).card : ℚ) ≤ 4 := by exact_mod_cast four l (hT h)
      rw [div_le_iff₀ (by linarith : (0:ℚ) < l)]
      linarith
    have light : ∑ l ∈ T, ((B l).card : ℚ)/l ≤ 26/5 := by
      have h := high_harmonic (by omega : 64 < z) T (fun l h => (ok l (hT h)).1) (fun l h => (le_max_right _ _).trans_lt (ht l h)) bound (fun l h => lo l h)
      calc
        _ ≤ ∑ l ∈ T, 4 * ((1:ℚ)/l) := by
          apply sum_le_sum
          intro l hl
          rw [← mul_div_assoc,mul_one]
          exact div_le_div_of_nonneg_right (by exact_mod_cast four l (hT hl)) (by positivity)
        _ ≤ _ := by rw [← mul_sum]; linarith
    have h := fast_block (K:=20) ih' (show Ok B (P ∪ T) by rwa [eq])
      disjoint_sdiff (by omega : 0 < z)
      (by omega) bound (cost tiny (by push_cast; linarith))
    rw [eq] at h

    rw [← sq z] at h
    rwa [← pow_mul,← pow_add] at h

end Barycenter.Sifting

namespace Barycenter.Sifting
open Finset
set_option maxHeartbeats 1500000

def leftOver (B : ℕ → Finset ℕ) (N z : ℕ) : Finset ℕ :=
  Pool N 1 0 B z.primesLE

def model (B : ℕ → Finset ℕ) (N z : ℕ) : ℚ := mainTerm N 1 B z.primesLE

lemma one_hit {B : ℕ → Finset ℕ} {N z l : ℕ}
    (ctrl : Controlled B z.primesLE (z^80) (z^2))
    (hl : Nat.Prime l) (hlt : z < l) (len : l*z^82 ≤ N)
    (hb : ∀ b ∈ B l, b < l) (four : (B l).card ≤ 4) :
    (((leftOver B N z).filter (fun x => x%l ∈ B l)).card : ℚ) ≤
      5*model B N z*(1/l) := by
  have cop : ∀ i ∈ z.primesLE, l.Coprime i := by
    intro i hi
    have hh := Nat.mem_primesLE.mp hi
    exact (Nat.coprime_primes hl hh.2).mpr (by have := hh.1; omega)
  have size : l*z^80*(z^2)^1 ≤ N := by
    rw [pow_one,mul_assoc,← pow_add]; exact len
  have hm : mainTerm N l B z.primesLE = model B N z * (1/l) := by
    unfold model mainTerm
    push_cast
    ring
  have pos : 0 ≤ mainTerm N l B z.primesLE :=
    le_trans (by positivity) (ctrl 1 N l 0 hl.pos cop size).1
  have hit (b : ℕ) (h : b ∈ B l) :
      (((leftOver B N z).filter (fun x => x%l=b)).card : ℚ) ≤
        (5/4)*mainTerm N l B z.primesLE := by
    unfold leftOver
    rw [subpool (Nat.coprime_one_left l) (hb b h),one_mul]
    have hi := (ctrl 1 N l (join 1 l 0 b (Nat.coprime_one_left l)) hl.pos cop size).2
    have he := le_abs_self (err B z.primesLE N l (join 1 l 0 b (Nat.coprime_one_left l)))
    unfold err at hi he
    linarith
  rw [← sum_card_fiberwise_eq_card_filter _ (B l) (fun x => x%l),Nat.cast_sum]
  apply le_trans (sum_le_sum hit)
  rw [sum_const,nsmul_eq_mul]
  have h : ((B l).card:ℚ) ≤ 4 := by exact_mod_cast four
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
  rw [hm]
  exact le_of_eq (by ring)

lemma tail_loss {B : ℕ → Finset ℕ} {N z y R : ℕ} (hz : 2 ≤ z)
    (hzy : z ≤ y) (hyr : y ≤ R) (len : R*z^82 ≤ N) (ok : Ok B R.primesLE)
    (four : ∀ i, (B i).card ≤ 4) :
    ((leftOver B N y).card : ℚ) ≤ (leftOver B N R).card +
      5*model B N z*(∑ l ∈ R.primesLE \ y.primesLE, (1:ℚ)/l) := by
  let T := R.primesLE \ y.primesLE
  let H := fun l => (leftOver B N z).filter (fun x => x%l ∈ B l)
  have sub : leftOver B N y ⊆ leftOver B N R ∪ T.biUnion H := by
    intro x h
    obtain ⟨hx,hmod,hg⟩ := mem_filter.mp h
    by_cases h' : ∀ l ∈ R.primesLE, x%l ∉ B l
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hmod,h'⟩)
    push Not at h'
    obtain ⟨l,hl,hit⟩ := h'
    have hT : l ∈ T := mem_sdiff.mpr ⟨hl,fun hm => hg l hm hit⟩
    have h₀ : x ∈ leftOver B N z :=
      mem_filter.mpr ⟨hx,hmod,fun i hi => hg i (Nat.primesLE_mono hzy hi)⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,hT,mem_filter.mpr ⟨h₀,hit⟩⟩)
  have bound : (leftOver B N y).card ≤ (leftOver B N R).card + ∑ l ∈ T, (H l).card :=
    le_trans (card_le_card sub) ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have ctrl := full_control B z z.primesLE hz
    (fun l h => ok l (Nat.primesLE_mono (hzy.trans hyr) h))
    (fun l h => (Nat.mem_primesLE.mp h).1) (fun l _ => four l)
  have each (l : ℕ) (hl : l ∈ T) : ((H l).card : ℚ) ≤ 5*model B N z*(1/l) := by
    obtain ⟨hr,hy⟩ := mem_sdiff.mp hl
    have hp := Nat.mem_primesLE.mp hr
    have ht : y < l := lt_of_not_ge (fun h => hy (Nat.mem_primesLE.mpr ⟨h,hp.2⟩))
    exact one_hit ctrl hp.2 (hzy.trans_lt ht) ((Nat.mul_le_mul_right _ hp.1).trans len)
      (ok l hr).2.1 (four l)
  have h := (Nat.cast_le (α:=ℚ)).mpr bound
  rw [Nat.cast_add,Nat.cast_sum] at h
  rw [Finset.mul_sum]
  exact h.trans (add_le_add_right (sum_le_sum each) _)

end Barycenter.Sifting
namespace Barycenter
open Sifting Finset
set_option maxHeartbeats 1300000

def forbidden (a b l : ℕ) : Finset ℕ := {a%l,b%l,(l-a%l)%l,(l-b%l)%l}

lemma bounded (a b l : ℕ) : (forbidden a b l).card ≤ 4 := by
  unfold forbidden
  have h₁ := Finset.card_insert_le (a%l) ({b%l,(l-a%l)%l,(l-b%l)%l} : Finset ℕ)
  have h₂ := Finset.card_insert_le (b%l) ({(l-a%l)%l,(l-b%l)%l} : Finset ℕ)
  have h₃ := Finset.card_insert_le ((l-a%l)%l) ({(l-b%l)%l} : Finset ℕ)
  rw [Finset.card_singleton] at h₃
  omega

lemma forbidden_small {l : ℕ} (a b : ℕ) (hl : 0 < l) :
    ∀ x ∈ forbidden a b l, x < l := by
  simp only [forbidden,mem_insert,mem_singleton]
  rintro x (rfl|rfl|rfl|rfl) <;> exact Nat.mod_lt _ hl

lemma admissible {a b l x : ℕ} (hl : 0 < l)
    (good : x%l ∉ forbidden a b l) : Avoid a b l x := by
  simp only [forbidden,mem_insert,mem_singleton,not_or] at good
  have neg (c : ℕ) (hc : x%l ≠ (l-c%l)%l) : (c+x)%l ≠ 0 := by
    intro hz
    have h : c+x ≡ c+(l-c%l) [MOD l] := by
      have hh : c+(l-c%l) ≡ 0 [MOD l] := by
        have hle := Nat.mod_lt c hl
        have h' := (Nat.mod_modEq c l).add (Nat.ModEq.refl (l-c%l))
        rw [Nat.add_sub_of_le hle.le] at h'
        exact h'.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
      exact (show c+x ≡ 0 [MOD l] from hz.trans (Nat.zero_mod _).symm).trans hh.symm
    exact hc (Nat.ModEq.add_left_cancel (Nat.ModEq.refl c) h)
  exact ⟨Ne.symm good.1,Ne.symm good.2.1,neg a good.2.2.1,neg b good.2.2.2⟩



lemma forbidden_ok {a b : ℕ} (h2 : a%2=b%2) (h3 : a%3=b%3) (z : ℕ) :
    Ok (forbidden a b) z.primesLE := by
  intro l hl
  have hp := (Nat.mem_primesLE.mp hl).2
  refine ⟨hp,forbidden_small a b hp.pos,?_⟩
  by_cases h : l = 2
  · subst l
    have hh : (2-b%2)%2 = b%2 := by omega
    simp [forbidden,h2,hh]
  by_cases h' : l = 3
  · subst l
    simp only [forbidden,h3,insert_idem,insert_eq_of_mem (mem_singleton_self _)]
    have h := Finset.card_insert_le (b%3) ({(3-b%3)%3} : Finset ℕ)
    rw [Finset.card_singleton] at h
    omega
  have hn : l ≠ 4 := by intro hf; subst l; norm_num at hp
  have := hp.two_le
  exact lt_of_le_of_lt (bounded a b l) (by omega)

lemma pool_positive {a b z n : ℕ} (hn : 262144 ≤ n) (hz : 3 ≤ z)
    (h2 : a%2=b%2) (h3 : a%3=b%3) (hu : z^83 ≤ n) :
    1 < (leftOver (forbidden a b) (n/2-2) z).card := by
  have ctrl := full_control _ z _ (by omega) (forbidden_ok h2 h3 z)
    (fun l h => (Nat.mem_primesLE.mp h).1) (fun l _ => bounded a b l)
  have size : 1*z^80*(z^2)^1 ≤ n/2-2 := by
    have h : z^82*3 ≤ n := by
      exact (Nat.mul_le_mul_left _ hz).trans (by rw [← pow_succ]; exact hu)
    rw [one_mul,pow_one,← pow_add,show (80:ℕ)+2=82 by decide]
    omega
  obtain ⟨hm,he⟩ := ctrl 1 (n/2-2) 1 0 (by decide)
    (fun l _ => Nat.coprime_one_left l) size
  have ha := neg_le_abs (err (forbidden a b) z.primesLE (n/2-2) 1 0)
  unfold err at ha he
  have h : (1:ℚ) < (leftOver (forbidden a b) (n/2-2) z).card := by
    unfold leftOver
    linarith
  exact_mod_cast h

lemma of_large_pool {a b z n : ℕ}
    (h : 1 < (leftOver (forbidden a b) (n/2-2) z).card) :
    ∃ x : ℕ, 0 < x ∧ x < n/2-2 ∧ ∀ l ∈ z.primesLE, Avoid a b l x := by
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({0} : Finset ℕ).card < (leftOver (forbidden a b) (n/2-2) z).card by simpa using h)
  simp only [mem_singleton] at hx'
  obtain ⟨hN,_,hg⟩ := mem_filter.mp hx
  exact ⟨x,by omega,mem_range.mp hN,fun l hl =>
    admissible (Nat.mem_primesLE.mp hl).2.pos (hg l hl)⟩

def center (n e p : ℕ) : ℕ := 2*p+e+1-((2*p+e+1+(2*n+2*e))%3)
def classes (n e p : ℕ) := forbidden (center n e p) (2*n+2*e-center n e p)

lemma classes_ok {n e p : ℕ} (hn : 262144 ≤ n) (hm : Mid n p) (z : ℕ) :
    Ok (classes n e p) z.primesLE := by
  unfold classes center
  unfold Mid at hm
  exact forbidden_ok (by omega) (by omega) z

theorem pool_to_sieve {n e p z : ℕ} (hn : 262144 ≤ n) (hm : Mid n p)
    (h : 1 < (leftOver (classes n e p) (n/2-2) z).card) : SievedChild z.primesLE n e p := by
  unfold Mid at hm
  let m := 2*n+2*e
  let a := 2*p+e+1-((2*p+e+1+m)%3)
  let b := m-a
  have ha : 2*p+e ≤ a+1 ∧ a ≤ 2*p+e+1 := by unfold a; omega
  have hab : a+b=m := by unfold b m; omega
  have h2 : a%2=b%2 := by unfold m at hab; omega
  have h3 : a%3=b%3 := by unfold a at hab ⊢; omega
  obtain ⟨x,hx0,hx',good⟩ := of_large_pool (a:=a) (b:=b) (n:=n) h
  have ha' : x+1 < a := by omega
  have hb' : x+1 < b := by unfold m at hab; omega
  let T := z.primesLE
  have ap := rough_add (S := T) ha' (fun l hl => (good l hl).2.2.1)
  have bp := rough_add (S := T) hb' (fun l hl => (good l hl).2.2.2)
  have am := rough_sub (S := T) ha' (fun l hl => (good l hl).1)
  have bm := rough_sub (S := T) hb' (fun l hl => (good l hl).2.1)
  unfold m at hab
  have eqp : 2*n+2*e-(a+x) = b-x := by omega
  have eqm : 2*n+2*e-(a-x) = b+x := by omega
  by_cases hab' : a ≤ b
  · exact ⟨a+x,a-x,by omega,by omega,by omega,by unfold Mid; omega,
      by unfold Nat.dist; omega, ap, by rwa [eqp], am, by rwa [eqm]⟩
  · exact ⟨a-x,a+x,by omega,by omega,by omega,by unfold Mid; omega,
      by unfold Nat.dist; omega, am, by rwa [eqm], ap, by rwa [eqp]⟩








lemma rough_to_prime {u m : ℕ} (hu : u ≤ m) (hr : Rough m.sqrt.primesLE u) : u.Prime := by
  have h₁ := hr.1
  by_contra hp
  have hd := Nat.minFac_prime (by omega : u ≠ 1)
  have hsq := (Nat.le_div_iff_mul_le hd.pos).mp (Nat.minFac_le_div (by omega) hp)
  exact hr.2 _ (Nat.mem_primesLE.mpr ⟨Nat.le_sqrt.mpr (hsq.trans hu),hd⟩) (Nat.minFac_dvd u)

lemma to_child {n e p : ℕ} (h : SievedChild (2*n+2*e).sqrt.primesLE n e p) : Child n e p := by
  obtain ⟨q,r,hq,hr,ne,hc,hd,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨q,r,⟨hq,rough_to_prime hq.le h₁,rough_to_prime (Nat.sub_le _ _) h₂⟩,
    ⟨hr,rough_to_prime hr.le h₃,rough_to_prime (Nat.sub_le _ _) h₄⟩,
    ne,hc,hd.trans (by decide)⟩

theorem threshold {n e p z y : ℕ} (hn : 262144 ≤ n) (hm : Mid n p)
    (hz : 2 ≤ z) (hzy : z ≤ y) (hyr : y ≤ (2*n+2*e).sqrt)
    (len : (2*n+2*e).sqrt * z^82 ≤ n/2-2)
    (mass : 1 + 5*model (classes n e p) (n/2-2) z *
      (∑ l ∈ (2*n+2*e).sqrt.primesLE \ y.primesLE, (1:ℚ)/l)
      < ((leftOver (classes n e p) (n/2-2) y).card : ℚ)) :
    Child n e p := by
  have loss := tail_loss hz hzy hyr len (classes_ok (e:=e) hn hm _)
    (fun l => bounded _ _ l)
  apply to_child
  apply pool_to_sieve hn hm
  have h : (1:ℚ) < (leftOver (classes n e p) (n/2-2) (2*n+2*e).sqrt).card := by linarith
  exact_mod_cast h


def Y := 83

theorem uniform_sieve {n e p z : ℕ} (hz : 3 ≤ z) (hn : 262144 ≤ n) (hm : Mid n p)
    (hu : z^83 ≤ n) : SievedChild z.primesLE n e p := by
  apply pool_to_sieve hn hm
  unfold Mid at hm
  unfold classes center
  exact pool_positive hn hz (by omega) (by omega) hu
lemma select_level (n y : ℕ) (hy : 1 ≤ y) :
    n < 8^y ∨ ∃ z, 8 ≤ z ∧ z ^ y ≤ n ∧ n < (z+1)^y := by
  have hex : ∃ k, n < (k+8)^y := by
    refine ⟨n,(by omega : n < n+8).trans_le ?_⟩
    exact (pow_one (n+8)).symm.le.trans (Nat.pow_le_pow_right (by omega) hy)
  have h : n < (Nat.find hex+8)^y := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, ¬ n < (j+8)^y := fun j hj => Nat.find_min hex hj
  generalize Nat.find hex = i at h hmin
  cases i with
  | zero => exact Or.inl h
  | succ k =>
    rw [show k+1+8=k+8+1 by omega] at h
    exact Or.inr ⟨k+8,by omega,le_of_not_gt (hmin k (Nat.lt_succ_self k)),h⟩

lemma rough_bound {z u m : ℕ} (hu : u ≤ m)
    (hm : m < (z+1)^(Y+1)) (h : Rough z.primesLE u) :
    1 < u ∧ u.primeFactorsList.length ≤ 83 := by
  have hprod (xs : List ℕ) (hx : ∀ l ∈ xs, z+1 ≤ l) : (z+1)^xs.length ≤ xs.prod := by
    induction xs with
    | nil => simp
    | cons l xs ih =>
      rw [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (hx l (by simp)) (ih (fun i hi => hx i (by simp [hi])))
  have low : (z+1)^u.primeFactorsList.length ≤ u := by
    refine (hprod _ ?_).trans_eq (Nat.prod_primeFactorsList (by have := h.1; omega : u ≠ 0))
    intro l hl
    have hh := Nat.prime_of_mem_primeFactorsList hl
    exact lt_of_not_ge (fun hlt => h.2 l (Nat.mem_primesLE.mpr ⟨hlt,hh⟩)
      (Nat.dvd_of_mem_primeFactorsList hl))
  refine ⟨h.1,?_⟩
  have lt : u.primeFactorsList.length < Y+1 := by
    by_contra! hge
    exact (not_le_of_gt hm) ((Nat.pow_le_pow_right (by omega) hge).trans (low.trans hu))
  exact Nat.le_of_lt_succ lt

def Almost (u : ℕ) : Prop := 1 < u ∧ u.primeFactorsList.length ≤ 83

theorem four_almost {n p e : ℕ} (hn : 262144 ≤ n) (hm : Mid n p) (he : e ≤ 1) :
    let m := 2*n+2*e
    ∃ q r : ℕ, q < m ∧ r < m ∧ q ≠ r ∧ Mid m q ∧ Nat.dist (q+r) (4*p+2*e) ≤ 2 ∧
      Almost q ∧ Almost (m-q) ∧ Almost r ∧ Almost (m-r) := by
  have hx : ∃ z, 7 ≤ z ∧ n < (z+1)^Y ∧ SievedChild z.primesLE n e p := by
    rcases select_level n Y (by decide) with small | ⟨z,hz,hk,hk'⟩
    · refine ⟨7,le_rfl,small,sieve hn hm _ (fun l h => (Nat.mem_primesLE.mp h).2) ?_⟩
      exact le_trans (by decide) hn
    · refine ⟨z,by omega,hk',?_⟩
      exact uniform_sieve (by omega) hn hm hk
  obtain ⟨z,hz,hn',hw⟩ := hx
  have upper : 2*n+2*e < (z+1)^(Y+1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left ((z+1)^Y) (by omega : 8 ≤ z+1)
    omega
  obtain ⟨q,r,hq,hr,ne,hc,hd,h₁,h₂,h₃,h₄⟩ := hw
  exact ⟨q,r,hq,hr,ne,hc,hd,rough_bound hq.le upper h₁,
    rough_bound (Nat.sub_le _ _) upper h₂,rough_bound hr.le upper h₃,
    rough_bound (Nat.sub_le _ _) upper h₄⟩





end Barycenter

-- Diagonal
namespace Barycenter.Diagonal
open Filter Finset Real
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

def centralDistinct (m : ℕ) := ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q+r=m ∧ Mid m q ∧ q ≠ r
def exceptionSet (N : ℕ) := (Ioc N (N+N)).filter fun m =>
  Even m ∧ 4*N ≤ 3*m ∧ 2*m ≤ 3*N ∧ ¬ centralDistinct m

lemma balanced_child {p e : ℕ} (h : centralDistinct (4*p+2*e)) : Child (2*p) e p := by
  obtain ⟨q,r,hq,hr,he,hc,hne⟩ := h
  have := hq.two_le
  have := hr.two_le
  have h₁ : 2*(2*p)+2*e-q=r := by omega
  have h₂ : 2*(2*p)+2*e-r=q := by omega
  exact ⟨q,r,⟨by omega,hq,by rwa [h₁]⟩,⟨by omega,hr,by rwa [h₂]⟩,hne,
    by unfold Mid at *; omega,by unfold Nat.dist; omega⟩

def slice (t : ℕ) := (Ioc (16*t) (17*t)).filter Nat.Prime
def bad (t : ℕ) := (slice t).filter fun p => ¬ (Child (2*p) 0 p ∧ Child (2*p) 1 p)

theorem transfer {t : ℕ} (ht : 1 ≤ t) :
    (bad t).card ≤ (exceptionSet (48*t)).card := by
  let f := fun p => if Child (2*p) 0 p then 4*p+2 else 4*p
  apply card_le_card_of_injOn f
  · intro p h
    obtain ⟨hp,hn⟩ := mem_filter.mp h
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    have hf : 4*p ≤ f p ∧ f p ≤ 4*p+2 := by unfold f; split <;> omega
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,?_,by omega,by omega,?_⟩
    · rw [Nat.even_iff]; unfold f; split <;> omega
    intro h₀
    unfold f at h₀
    split at h₀
    next h₁ => exact hn ⟨h₁,balanced_child (e:=1) h₀⟩
    next h₁ => exact h₁ (balanced_child (e:=0) h₀)
  intro i _ j _ he
  unfold f at he
  split at he <;> split at he <;> omega

lemma slice_lower :
    ∀ᶠ t : ℕ in atTop, (t:ℝ) ≤ 2*(slice t).card * log (48*t:ℕ) := by
  let F (v : ℕ) := ∑ p ∈ Ioc 0 v with p.Prime, log p
  have ht : Tendsto (fun v : ℕ => F v/v) atTop (𝓝 1) := by
    have h := (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop
      (show Nat.Coprime 1 1 by decide)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa [F,Function.comp_def,Nat.modEq_one] using h
  have h₁ := ht.eventually_lt_const (by norm_num : (1:ℝ)<129/128)
  have h₂ := ht.eventually_const_lt (by norm_num : (127:ℝ)/128<1)
  have h16 : Tendsto (fun t : ℕ => 16*t) atTop atTop :=
    tendsto_atTop_mono (fun t => show t ≤ 16*t by omega) tendsto_id
  have h17 : Tendsto (fun t : ℕ => 17*t) atTop atTop :=
    tendsto_atTop_mono (fun t => show t ≤ 17*t by omega) tendsto_id
  filter_upwards [h16.eventually h₁,h17.eventually h₂,eventually_ge_atTop (1:ℕ)] with t lo hi ht'
  have hf : F (17*t) = F (16*t) + ∑ p ∈ slice t, log p := by
    have hd : Disjoint ((Ioc 0 (16*t)).filter Nat.Prime) (slice t) := by
      apply disjoint_left.mpr
      intro p h h'
      have := (mem_Ioc.mp (mem_filter.mp h).1).2
      have := (mem_Ioc.mp (mem_filter.mp h').1).1
      omega
    unfold F
    rw [← sum_union hd]
    apply sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [slice,mem_union,mem_filter,mem_Ioc]
    by_cases h : Nat.Prime p <;> simp [h]
    omega
  have hu : (∑ p ∈ slice t, log p) ≤ (slice t).card * log (48*t:ℕ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p h
    have hp := mem_Ioc.mp (mem_filter.mp h).1
    exact Real.log_le_log (by exact_mod_cast (show 0<p by omega)) (by exact_mod_cast (show p≤48*t by omega))
  have lo' := (div_lt_iff₀ (by positivity : 0 < ((16*t:ℕ):ℝ))).mp lo
  have hi' := (lt_div_iff₀ (by positivity : 0 < ((17*t:ℕ):ℝ))).mp hi
  push_cast at lo' hi' hu ⊢
  linarith

end
end Barycenter.Diagonal

namespace Barycenter.Diagonal
open Filter Finset Real
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1100000

def GoodScale (N : ℕ) (C : ℝ) : Prop :=
  ((exceptionSet N).card:ℝ)*(log N)^2 ≤ C * N

theorem many_diagonals {C : ℝ} (hC : ∀ᶠ N : ℕ in atTop, GoodScale N C) :
    ∀ᶠ t : ℕ in atTop, 2*(bad t).card < (slice t).card := by
  have h48 : Tendsto (fun t : ℕ => 48*t) atTop atTop :=
    tendsto_atTop_mono (fun t => show t ≤ 48*t by omega) tendsto_id
  have hL := (Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp h48)).eventually_gt_atTop (192*C)
  filter_upwards [h48.eventually hC,hL,eventually_ge_atTop (1:ℕ),slice_lower]
    with t hc hl ht hsl
  let L := log ((48*t:ℕ):ℝ)
  have hlp : 0 < L := log_pos (by exact_mod_cast (show 1 < 48*t by omega))
  change 192*C < L at hl
  change ((exceptionSet (48*t)).card:ℝ)*L^2 ≤ C * ((48*t:ℕ):ℝ) at hc
  change (t:ℝ) ≤ 2*(slice t).card * L at hsl
  push_cast at hc
  have hbad : (bad t).card * L^2 ≤ C*(48*t) :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast transfer ht) (sq_nonneg L)) hc
  have hm := mul_lt_mul_of_pos_right hl (show 0 < (t:ℝ) by positivity)
  have hs := mul_le_mul_of_nonneg_right hsl hlp.le
  have h : (2:ℝ)*(bad t).card < (slice t).card := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg L)
    linarith
  exact_mod_cast h

theorem unbounded_balanced {C : ℝ} (hC : ∀ᶠ N : ℕ in atTop, GoodScale N C)
    (K : ℕ) :
    ∃ n p : ℕ, K ≤ n ∧ 262144 ≤ n ∧ Even n ∧ Pair n p ∧ Mid n p ∧
      n=2*p ∧ ∀ e : ℕ, e ≤ 1 → Child n e p := by
  obtain ⟨t,h,hK⟩ := ((many_diagonals hC).and (eventually_ge_atTop (262144+K))).exists
  obtain ⟨p,hp,hp'⟩ := exists_mem_notMem_of_card_lt_card
    (show (bad t).card < (slice t).card by omega)
  have hpair : Child (2*p) 0 p ∧ Child (2*p) 1 p := by
    by_contra badp
    exact hp' (mem_filter.mpr ⟨hp,badp⟩)
  obtain ⟨hr,hprime⟩ := mem_filter.mp hp
  have := (mem_Ioc.mp hr).1
  refine ⟨2*p,p,by omega,by omega,even_two_mul _,⟨by omega,hprime,?_⟩,
    by unfold Mid; omega,rfl,?_⟩
  · rwa [show 2*p-p=p by omega]
  intro e he
  interval_cases e
  · exact hpair.1
  · exact hpair.2

end
end Barycenter.Diagonal


-- Powers
-- Central version of the binary prime-power estimate. The two summands
-- must be distinct. Cf. lixiang90/AnalyticNumberTheory-Lean,
-- GoldbachBinaryPrimePowers.lean (Apache-2.0, antsrc/LICENSE).
namespace Barycenter.Diagonal
open Filter Finset Real
open scoped Topology Classical ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 1500000

def weight (N m : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, if i+j=m then Λ i * Λ j else 0

lemma weight_interval {N m : ℕ} (hm : N < m) :
    weight N m = ∑ i ∈ Icc (m-N) N, Λ i * Λ (m-i) := by
  have row (i : ℕ) (hi : i ∈ Icc 1 N) :
      (∑ j ∈ Icc 1 N, if i+j=m then Λ i * Λ j else 0) =
      if m-N ≤ i then Λ i * Λ (m-i) else 0 := by
    have := mem_Icc.mp hi
    simp_rw [show ∀ j : ℕ, i+j=m ↔ j=m-i from fun j => by omega]
    rw [sum_ite_eq']
    simp only [mem_Icc,show 1 ≤ m-i by omega,true_and,show m-i ≤ N ↔ m-N ≤ i by omega]
  unfold weight
  rw [sum_congr rfl row,← sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_Icc]
  omega

lemma low_without_distinct {N m : ℕ} (hN : 1 ≤ N)
    (he : m ∈ exceptionSet N) :
    weight N m ≤ 6 * Real.sqrt N * (log N)^2 := by
  obtain ⟨hm,_,hnear,_,bad⟩ := mem_filter.mp he
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hm
  let A := Icc (m-N) N
  let U := Icc 0 N
  let L := log N
  let R (i : ℕ) := (if i.Prime then 0 else Λ i) + if i=m/2 then L else 0
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 ≤ L := log_nonneg h1
  have pos (i : ℕ) : 0 ≤ R i := by unfold R; split_ifs <;> positivity
  have hR : ∑ i ∈ A, R i ≤ 3 * Real.sqrt N * L := by
    have sub : A ⊆ U := Icc_subset_Icc (Nat.zero_le _) le_rfl
    refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pos i)) ?_
    unfold R
    rw [sum_add_distrib,sum_ite_eq']
    have eq : (∑ i ∈ U, if i.Prime then 0 else Λ i) = Chebyshev.psi N - Chebyshev.theta N := by
      rw [Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast,sum_filter,
        ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hp : i.Prime <;> simp [hp,ArithmeticFunction.vonMangoldt_apply_prime]
    rw [eq]
    have hh : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr h1
    have hψ := Chebyshev.psi_sub_theta_le h1
    change _ ≤ 2*Real.sqrt N*L at hψ
    split <;> nlinarith
  have reflect (i : ℕ) (hi : i∈A) : m-i∈A := by
    have := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have eq : ∑ i ∈ A, R (m-i) = ∑ i ∈ A, R i := by
    refine sum_bij (fun i _ => m-i) reflect ?_ ?_ (fun _ _ => rfl)
    · intro i hi j hj e
      have := mem_Icc.mp hi
      have := mem_Icc.mp hj
      omega
    intro i hi
    exact ⟨m-i,reflect i hi,by have := mem_Icc.mp hi; omega⟩
  have log_le (i : ℕ) (hi : i∈A) : Λ i ≤ L := by
    have := mem_Icc.mp hi
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast this.2))
  have covered (i : ℕ) (hi : i∈A) : Λ i ≤ R i ∨ Λ (m-i) ≤ R (m-i) := by
    have := mem_Icc.mp hi
    by_cases hp : i.Prime
    · by_cases hq : (m-i).Prime
      · have hdiag : i=m-i := by
          by_contra hne
          exact bad ⟨i,m-i,hp,hq,by omega,by unfold Mid; omega,hne⟩
        have h : i=m/2 := by omega
        left
        unfold R
        rw [ite_eq_left hp,ite_eq_left h,zero_add]
        exact log_le i hi
      right
      unfold R
      rw [ite_eq_right hq]
      split <;> linarith
    left
    unfold R
    rw [ite_eq_right hp]
    split <;> linarith
  rw [weight_interval hlo]
  calc
    _ ≤ ∑ i ∈ A, (R i + R (m-i))*L := by
      apply sum_le_sum
      intro i hi
      rcases covered i hi with h|h
      · exact mul_le_mul (by linarith [pos (m-i)]) (log_le _ (reflect i hi))
          ArithmeticFunction.vonMangoldt_nonneg (add_nonneg (pos _) (pos _))
      rw [mul_comm (Λ i)]
      exact mul_le_mul (by linarith [pos i]) (log_le i hi)
        ArithmeticFunction.vonMangoldt_nonneg (add_nonneg (pos _) (pos _))
    _ = ((∑ i ∈ A, R i)+(∑ i ∈ A, R i))*L := by rw [← sum_mul,sum_add_distrib,eq]
    _ ≤ _ := by
      change _ ≤ 6 * Real.sqrt N * L^2
      linarith [mul_le_mul_of_nonneg_right hR hL]

end
end Barycenter.Diagonal


-- Scale
namespace Barycenter.Diagonal
open Filter Finset Real
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

def meanError (s : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ m ∈ Ioc N (N+N), |weight N m - s m*(N+N+1-m:ℕ)|

lemma scale_estimate {N : ℕ} {s : ℕ → ℝ} {c : ℝ} (hc : 0<c) (hN : 2 ≤ N)
    (pos : ∀ m : ℕ, Even m → 2 ≤ m → c ≤ s m)
    (hpw : 6*Real.sqrt N * (log N)^2 ≤ c*N/4) :
    (exceptionSet N).card * (c*N/4) ≤ meanError s N := by
  have h (m : ℕ) (hm : m ∈ exceptionSet N) :
      c*N/4 ≤ |weight N m - s m*(N+N+1-m:ℕ)| := by
    have hu := (low_without_distinct (by omega) hm).trans hpw
    obtain ⟨hl,he,_,hhi,_⟩ := mem_filter.mp hm
    have := mem_Ioc.mp hl
    have hpos := pos m he (by omega)
    have hlen : (N:ℝ) ≤ 2*((N+N+1-m:ℕ):ℝ) := by
      exact_mod_cast (show N ≤ 2*(N+N+1-m) by omega)
    exact le_trans (by linarith [mul_le_mul_of_nonneg_left hlen hc.le,
      mul_le_mul_of_nonneg_right hpos (Nat.cast_nonneg (α:=ℝ) (N+N+1-m))])
      (neg_le_abs (weight N m - s m*(N+N+1-m:ℕ)))
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg
    (show exceptionSet N ⊆ Ioc N (N+N) from filter_subset _ _) (fun _ _ _ => abs_nonneg _))

theorem scale_from_mean {s : ℕ → ℝ}
    (pos : ∃ c : ℝ, 0<c ∧ ∀ m : ℕ, Even m → 2 ≤ m → c ≤ s m)
    (mean : meanError s =O[atTop] (fun N : ℕ => (N:ℝ)^2/(log N)^2)) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, GoodScale N C := by
  obtain ⟨c,hc,hpos⟩ := pos
  obtain ⟨D,_,hD⟩ := mean.exists_pos
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hslow : ∀ᶠ N : ℕ in atTop, (24/c)*(log N)^2 ≤ Real.sqrt N := by
    have ho := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
    have ht := ((tendsto_const_nhds (x:=24/c)).mul ho).eventually
      (gt_mem_nhds (by simp : 24/c*0<1))
    filter_upwards [hcast.eventually ht,eventually_ge_atTop (1:ℕ)] with N h hN
    change 24/c*((Real.log N)^(2:ℝ)/(N:ℝ)^(1/2:ℝ))<1 at h
    rw [Real.rpow_two,← Real.sqrt_eq_rpow,← mul_div_assoc,
      div_lt_one (Real.sqrt_pos.mpr (by exact_mod_cast hN))] at h
    exact h.le
  refine ⟨4*D/c,?_⟩
  filter_upwards [hD,hslow,eventually_ge_atTop (2:ℕ)] with N hd hs hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hl : 0 < log N := log_pos (by exact_mod_cast (show 1<N by omega))
  have hpw : 6*Real.sqrt N * (log N)^2 ≤ c*N/4 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hc] at hs
    have h := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg N)
    rw [mul_right_comm (Real.sqrt _) c,← sq,Real.sq_sqrt hn.le] at h
    linarith
  have h := scale_estimate hc hN hpos hpw
  rw [Real.norm_of_nonneg (by unfold meanError; positivity),Real.norm_of_nonneg (by positivity)] at hd
  have h' := h.trans hd
  unfold GoodScale
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  rw [← mul_div_assoc D,le_div_iff₀ (by positivity)] at h'
  apply le_of_mul_le_mul_right _ hn
  linarith

lemma few_diagonals {C : ℝ} (hC : ∀ᶠ N : ℕ in atTop, GoodScale N C) (K : ℕ) :
    ∀ᶠ t : ℕ in atTop, K*(bad t).card < (slice t).card := by
  have h48 : Tendsto (fun t : ℕ => 48*t) atTop atTop :=
    tendsto_atTop_mono (fun t => show t ≤ 48*t by omega) tendsto_id
  have hL := (Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp h48)).eventually_gt_atTop (96*K*C)
  filter_upwards [h48.eventually hC,hL,eventually_ge_atTop (1:ℕ),slice_lower]
    with t hc hl ht hsl
  let L := log ((48*t:ℕ):ℝ)
  have hlp : 0 < L := log_pos (by exact_mod_cast (show 1 < 48*t by omega))
  change 96*K*C < L at hl
  change ((exceptionSet (48*t)).card:ℝ)*L^2 ≤ C * ((48*t:ℕ):ℝ) at hc
  change (t:ℝ) ≤ 2*(slice t).card * L at hsl
  push_cast at hc
  have hbad : (bad t).card * L^2 ≤ C*(48*t) :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast transfer ht) (sq_nonneg L)) hc
  have hm := mul_lt_mul_of_pos_right hl (show 0 < (t:ℝ) by positivity)
  have hs := mul_le_mul_of_nonneg_right hsl hlp.le
  have h : (K:ℝ)*(bad t).card < (slice t).card := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg L)
    linarith [mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg (α:=ℝ) K)]
  exact_mod_cast h

end
end Barycenter.Diagonal


-- Thin
-- Central version of the binary prime-power estimate. The two summands
-- must be distinct. Cf. lixiang90/AnalyticNumberTheory-Lean,
-- GoldbachBinaryPrimePowers.lean (Apache-2.0, antsrc/LICENSE).
namespace Barycenter.Diagonal
open Filter Finset Real
open scoped Topology Classical ArithmeticFunction.vonMangoldt
noncomputable section
set_option maxHeartbeats 1500000


def heads (N m : ℕ) := (Icc (m-N) N).filter fun i => m<2*i ∧ i.Prime ∧ (m-i).Prime

def Thin (N m : ℕ) := 16*((heads N m).card:ℝ)*(log N)^2 < N

def scarce (N : ℕ) := (Ioc N (N+N)).filter fun m =>
  Even m ∧ 4*N ≤ 3*m ∧ 2*m ≤ 3*N ∧ Thin N m

lemma mass_bound {N m : ℕ} (hN : 1 ≤ N)
    (he : m ∈ scarce N) :
    weight N m ≤ (6 * Real.sqrt N + 2*(heads N m).card) * (log N)^2 := by
  obtain ⟨hm,_,hnear,_,bad⟩ := mem_filter.mp he
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hm
  let A := Icc (m-N) N
  let U := Icc 0 N
  let L := log N
  let R (i : ℕ) := (if i.Prime then 0 else Λ i) + (if i=m/2 then L else 0) + if i∈heads N m then L else 0
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 ≤ L := log_nonneg h1
  have pos (i : ℕ) : 0 ≤ R i := by unfold R; split_ifs <;> positivity
  have hR : ∑ i ∈ A, R i ≤ 3 * Real.sqrt N * L + (heads N m).card*L := by
    have sub : A ⊆ U := Icc_subset_Icc (Nat.zero_le _) le_rfl
    refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pos i)) ?_
    unfold R
    have hsub : U.filter (fun i => i∈heads N m) = heads N m :=
      filter_mem_eq_inter |>.trans (inter_eq_right.mpr ((filter_subset _ _).trans sub))
    rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',← sum_filter,hsub,sum_const,nsmul_eq_mul]
    apply add_le_add_left
    have eq : (∑ i ∈ U, if i.Prime then 0 else Λ i) = Chebyshev.psi N - Chebyshev.theta N := by
      rw [Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast,sum_filter,
        ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hp : i.Prime <;> simp [hp,ArithmeticFunction.vonMangoldt_apply_prime]
    rw [eq]
    have hh : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr h1
    have hψ := Chebyshev.psi_sub_theta_le h1
    change _ ≤ 2*Real.sqrt N*L at hψ
    split <;> nlinarith
  have reflect (i : ℕ) (hi : i∈A) : m-i∈A := by
    have := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have eq : ∑ i ∈ A, R (m-i) = ∑ i ∈ A, R i := by
    refine sum_bij (fun i _ => m-i) reflect ?_ ?_ (fun _ _ => rfl)
    · intro i hi j hj e
      have := mem_Icc.mp hi
      have := mem_Icc.mp hj
      omega
    intro i hi
    exact ⟨m-i,reflect i hi,by have := mem_Icc.mp hi; omega⟩
  have log_le (i : ℕ) (hi : i∈A) : Λ i ≤ L := by
    have := mem_Icc.mp hi
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast this.2))

  have covered (i : ℕ) (hi : i∈A) : Λ i ≤ R i ∨ Λ (m-i) ≤ R (m-i) := by
    have hmem := mem_Icc.mp hi
    have large (j : ℕ) (hj : j∈heads N m) (ha : j ∈ A) : Λ j ≤ R j := by
      apply le_trans (log_le j ha)
      unfold R
      rw [ite_eq_left hj]
      exact le_add_of_nonneg_left (by split_ifs <;> positivity)
    by_cases hp : i.Prime
    · by_cases hq : (m-i).Prime
      · rcases lt_trichotomy m (2*i) with h|h|h
        · exact Or.inl (large _ (mem_filter.mpr ⟨hi,h,hp,hq⟩) hi)
        · left
          apply le_trans (log_le i hi)
          have eqi : i=m/2 := by omega
          unfold R
          rw [ite_eq_left hp,ite_eq_left eqi,zero_add]
          exact le_add_of_nonneg_right (by split <;> positivity)
        · right
          apply large _ _ (reflect i hi)
          exact mem_filter.mpr ⟨reflect i hi,by omega,hq,by rwa [show m-(m-i)=i by omega]⟩
      right
      unfold R
      rw [ite_eq_right hq]
      split_ifs <;> linarith
    left
    unfold R
    rw [ite_eq_right hp]
    split_ifs <;> linarith
  rw [weight_interval hlo]
  calc
    _ ≤ ∑ i ∈ A, (R i + R (m-i))*L := by
      apply sum_le_sum
      intro i hi
      rcases covered i hi with h|h
      · exact mul_le_mul (by linarith [pos (m-i)]) (log_le _ (reflect i hi))
          ArithmeticFunction.vonMangoldt_nonneg (add_nonneg (pos _) (pos _))
      rw [mul_comm (Λ i)]
      exact mul_le_mul (by linarith [pos i]) (log_le i hi)
        ArithmeticFunction.vonMangoldt_nonneg (add_nonneg (pos _) (pos _))
    _ = ((∑ i ∈ A, R i)+(∑ i ∈ A, R i))*L := by rw [← sum_mul,sum_add_distrib,eq]
    _ ≤ _ := by
      change _ ≤ (6 * Real.sqrt N + 2*(heads N m).card) * L^2
      linarith [mul_le_mul_of_nonneg_right hR hL]


def Regular (N : ℕ) (C : ℝ) : Prop :=
  ((scarce N).card:ℝ)*(log N)^2 ≤ C * N

lemma scarce_estimate {N : ℕ} {s : ℕ → ℝ} (hN : 2 ≤ N)
    (pos : ∀ m : ℕ, Even m → 2 ≤ m → 1 ≤ s m)
    (hpw : 6*Real.sqrt N * (log N)^2 ≤ (N:ℝ)/8) :
    (scarce N).card * ((N:ℝ)/4) ≤ meanError s N := by
  have h (m : ℕ) (hm : m ∈ scarce N) :
      (N:ℝ)/4 ≤ |weight N m - s m*(N+N+1-m:ℕ)| := by
    have hu := mass_bound (by omega) hm
    obtain ⟨hl,he,_,hhi,thin⟩ := mem_filter.mp hm
    unfold Thin at thin
    have := mem_Ioc.mp hl
    have hpos := pos m he (by omega)
    have hlen : (N:ℝ) ≤ 2*((N+N+1-m:ℕ):ℝ) := by
      exact_mod_cast (show N ≤ 2*(N+N+1-m) by omega)
    apply le_trans _ (neg_le_abs (weight N m - s m*(N+N+1-m:ℕ)))
    linarith [mul_le_mul_of_nonneg_right hpos (Nat.cast_nonneg (α:=ℝ) (N+N+1-m))]
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg
    (show scarce N ⊆ Ioc N (N+N) from filter_subset _ _) (fun _ _ _ => abs_nonneg _))

theorem regular_from_mean {s : ℕ → ℝ}
    (pos : ∀ m : ℕ, Even m → 2 ≤ m → 1 ≤ s m)
    (mean : meanError s =O[atTop] (fun N : ℕ => (N:ℝ)^2/(log N)^2)) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, Regular N C := by
  obtain ⟨D,_,hD⟩ := mean.exists_pos
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hslow : ∀ᶠ N : ℕ in atTop, (48)*(log N)^2 ≤ Real.sqrt N := by
    have ho := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
    have ht := ((tendsto_const_nhds (x:=48)).mul ho).eventually
      (gt_mem_nhds (by simp : (48:ℝ)*0<1))
    filter_upwards [hcast.eventually ht,eventually_ge_atTop (1:ℕ)] with N h hN
    change 48*((Real.log N)^(2:ℝ)/(N:ℝ)^(1/2:ℝ))<1 at h
    rw [Real.rpow_two,← Real.sqrt_eq_rpow,← mul_div_assoc,
      div_lt_one (Real.sqrt_pos.mpr (by exact_mod_cast hN))] at h
    exact h.le
  refine ⟨4*D,?_⟩
  filter_upwards [hD,hslow,eventually_ge_atTop (2:ℕ)] with N hd hs hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hl : 0 < log N := log_pos (by exact_mod_cast (show 1<N by omega))

  have hpw : 6*Real.sqrt N * (log N)^2 ≤ (N:ℝ)/8 := by
    have h := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg N)
    rw [← sq,Real.sq_sqrt hn.le] at h
    linarith
  have h := scarce_estimate hN pos hpw
  rw [Real.norm_of_nonneg (by unfold meanError; positivity),Real.norm_of_nonneg (by positivity)] at hd
  have h' := h.trans hd
  unfold Regular
  rw [← mul_div_assoc D,le_div_iff₀ (by positivity)] at h'
  apply le_of_mul_le_mul_right _ hn
  linarith

end
end Barycenter.Diagonal


-- Euler

namespace Barycenter.Moment
open Sifting Finset Real
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

def units (S : Finset ℕ) (z : ℕ) :=
  (Icc 1 z).filter fun i => ∀ p ∈ S, ¬p ∣ i

def V (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 - 1/(p:ℝ))

lemma unit_harmonic (S : Finset ℕ) (z : ℕ) (hs : ∀ p ∈ S, p.Prime) :
    (harmonic z:ℝ)*V S ≤ ∑ i ∈ units S z, ((i:ℝ)⁻¹) := by
  induction S using Finset.induction_on with
  | empty => simp [V,units,harmonic_eq_sum_Icc]
  | @insert p S hp ih =>
    have hp' := hs p (mem_insert_self _ _)
    have hp₁ := hp'.pos
    have hp₂ : 1 ≤ (p:ℝ) := by exact_mod_cast hp'.one_lt.le
    have hn : 0 ≤ 1-1/(p:ℝ) := by
      rw [sub_nonneg,div_le_iff₀ (by positivity),one_mul]; exact hp₂
    specialize ih (fun i h => hs i (mem_insert_of_mem h))
    let A := units S z
    let D := A.filter fun i => p ∣ i
    have hm (i : ℕ) (hi : i ∈ D) : i/p ∈ A := by
      obtain ⟨hi,hd⟩ := mem_filter.mp hi
      obtain ⟨hi,hok⟩ := mem_filter.mp hi
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
      have h₃ := Nat.le_of_dvd h₁ hd
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos h₃ hp₁,(Nat.div_le_self _ _).trans h₂⟩,?_⟩
      exact fun l hl hd' => hok l hl (dvd_trans hd' (Nat.div_dvd_of_dvd hd))
    have inj : Set.InjOn (fun i : ℕ => i/p) D := by
      intro i hi j hj h
      exact (Nat.div_mul_cancel (mem_filter.mp hi).2).symm.trans
        ((congrArg (fun k : ℕ => k*p) h).trans (Nat.div_mul_cancel (mem_filter.mp hj).2))
    have hD : ∑ i ∈ D, (i:ℝ)⁻¹ ≤ (∑ i ∈ A, (i:ℝ)⁻¹)*(1/p) := by
      let B := D.image fun i => i/p
      have sub : B ⊆ A := image_subset_iff.mpr hm
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg sub (f:= fun i : ℕ => (i:ℝ)⁻¹)
          (fun _ _ _ => by positivity)) (by positivity))
      unfold B
      rw [sum_image inj,sum_mul]
      refine sum_le_sum fun i hi => ?_
      have he : ((i/p:ℕ):ℝ)*p = i := by exact_mod_cast Nat.div_mul_cancel (mem_filter.mp hi).2
      rw [one_div,← mul_inv,he]
    have eq : units (insert p S) z = A.filter (fun i => ¬ p ∣ i) := by
      ext i; simp only [A,units,mem_filter,forall_mem_insert]; tauto
    have hd := sum_filter_add_sum_filter_not A (fun i => p ∣ i) (fun i : ℕ => (i:ℝ)⁻¹)
    rw [eq]
    unfold V
    rw [prod_insert hp,← mul_assoc,mul_right_comm]
    refine (mul_le_mul_of_nonneg_right ih hn).trans ?_
    change (∑ i ∈ A, (i:ℝ)⁻¹)*(1-1/p) ≤ _
    unfold D at hD
    linarith

lemma euler_bound {z : ℕ} (_hz : 2 ≤ z) :
    V z.primesLE * log (z+1:ℕ) ≤ 1 := by
  have h := unit_harmonic z.primesLE z (fun _ h => (Nat.mem_primesLE.mp h).2)
  have hs : units z.primesLE z ⊆ {1} := by
    intro i h
    obtain ⟨hi,hg⟩ := mem_filter.mp h
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    apply mem_singleton.mpr
    by_contra ne
    exact hg i.minFac (Nat.mem_primesLE.mpr ⟨(Nat.minFac_le hl).trans hu,Nat.minFac_prime ne⟩)
      (Nat.minFac_dvd _)
  have pos : 0 ≤ V z.primesLE := by
    apply prod_nonneg
    intro p hp
    have h₂ : (1:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
    rw [sub_nonneg,div_le_iff₀ (by linarith : 0<(p:ℝ)),one_mul]
    exact h₂
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right (log_add_one_le_harmonic z) pos).trans (h.trans ?_)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  simp

end
end Barycenter.Moment

namespace Barycenter.Moment
open Sifting Finset Real
noncomputable section
open scoped Classical
set_option maxHeartbeats 1300000

lemma harmonic_grow {T : Finset ℕ} {z : ℕ} (hz : 1 ≤ z) (lo : ∀ l ∈ T, 2 ≤ l)
    (hi : ∀ l ∈ T, l ≤ z) :
    (∑ l ∈ T, 1/(l:ℝ)) ≤ log z ∧ (∑ l ∈ T, 1/((l:ℝ)*l)) ≤ 1-1/z := by
  induction T using Finset.induction_on_max generalizing z with
  | empty =>
    simp only [sum_empty]
    have h : (1:ℝ) ≤ z := by exact_mod_cast hz
    exact ⟨log_nonneg h,sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) h |>.trans (by norm_num))⟩
  | insert l T hlt ih =>
    have hl := lo l (mem_insert_self _ _)
    have hu := hi l (mem_insert_self _ _)
    specialize ih (show 1 ≤ l-1 by omega) (fun i h => lo i (mem_insert_of_mem h))
      (fun i h => by have := hlt i h; omega)
    have hn : l ∉ T := fun h => (lt_irrefl _) (hlt _ h)
    rw [sum_insert hn,sum_insert hn]
    have hle : (2:ℝ) ≤ l := by exact_mod_cast hl
    have h₁ : 0 < (l:ℝ)-1 := by linarith
    have h₂ : 0 < (l:ℝ) := by linarith
    have hm : (l:ℝ) ≤ z := by exact_mod_cast hu
    rw [Nat.cast_sub (by omega : 1 ≤ l),Nat.cast_one] at ih
    constructor
    · apply le_trans _ (Real.log_le_log h₂ hm)
      have h := Real.log_le_sub_one_of_pos (div_pos h₁ h₂)
      rw [Real.log_div h₁.ne' h₂.ne',sub_div,div_self h₂.ne'] at h
      linarith
    · refine le_trans ?_ (sub_le_sub_left (one_div_le_one_div_of_le h₂ hm) _)
      have h : 1/((l:ℝ)*l) ≤ 1/((l:ℝ)-1)-1/l := by
        field_simp
        nlinarith
      linarith

lemma linear_factor {T : Finset ℕ} {z : ℕ} (hz : 1 ≤ z) (lo : ∀ l ∈ T, 2 ≤ l)
    (hi : ∀ l ∈ T, l ≤ z) (A : ℕ) :
    (∏ l ∈ T, (1+(A:ℝ)/l)) ≤ (z:ℝ)^A := by
  have h := (harmonic_grow hz lo hi).1
  have ht := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) A)
  rw [mul_sum] at ht
  rw [← Real.log_le_log_iff (prod_pos (by intros; positivity)) (by positivity),
    Real.log_pow,Real.log_prod (by intros; positivity)]
  refine le_trans (sum_le_sum ?_) ht
  intro i _
  have := Real.log_le_sub_one_of_pos (show 0 < 1+(A:ℝ)/i by positivity)
  rw [← mul_div_assoc,mul_one]
  linarith

lemma square_factor {T : Finset ℕ} {z : ℕ} (hz : 1 ≤ z) (lo : ∀ l ∈ T, 2 ≤ l)
    (hi : ∀ l ∈ T, l ≤ z) (A : ℕ) :
    (∏ l ∈ T, (1+(A:ℝ)/(l*l))) ≤ Real.exp A := by
  have h := (harmonic_grow hz lo hi).2.trans (sub_le_self _ (by positivity))
  have ht := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) A)
  rw [mul_sum,mul_one] at ht
  rw [← Real.log_le_log_iff (prod_pos (by intros; positivity)) (Real.exp_pos _),
    Real.log_exp,Real.log_prod (by intros; positivity)]
  refine le_trans (sum_le_sum ?_) ht
  intro i _
  have := Real.log_le_sub_one_of_pos (show 0 < 1+(A:ℝ)/(i*i) by positivity)
  rw [← mul_div_assoc,mul_one]
  linarith

end
end Barycenter.Moment

-- BVMertens
namespace Barycenter.Sifting
open Finset Real
set_option maxHeartbeats 1600000

lemma product_factorial (T : Finset ℕ) (N : ℕ) (hs : ∀ l ∈ T, Nat.Prime l) :
    ∏ l ∈ T, l^(N/l) ∣ N.factorial := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert l T hl ih =>
    rw [prod_insert hl]
    have hp := hs l (mem_insert_self _ _)
    have hT : ∀ i ∈ T, Nat.Prime i := fun i hi => hs i (mem_insert_of_mem hi)
    have hco : (l^(N/l)).Coprime (∏ i ∈ T, i^(N/i)) :=
      Nat.Coprime.prod_right (fun i hi =>
        Nat.Coprime.pow _ _ ((Nat.coprime_primes hp (hT i hi)).mpr (by rintro rfl; contradiction)))
    refine hco.mul_dvd_of_dvd_of_dvd ?_ (ih hT)
    refine dvd_trans ?_ (Nat.factorial_dvd_factorial (Nat.mul_div_le N l))
    rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_pos _).ne',
      Nat.factorization_factorial_mul hp]
    omega



lemma log_weight {N : ℕ} (hN : 0 < N) (T : Finset ℕ)
    (hs : ∀ l ∈ T, Nat.Prime l) (hhi : ∀ l ∈ T, l ≤ N) :
    ∑ l ∈ T, log (l:ℝ)/l ≤ log (N:ℝ) + log 4 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hprod := (Nat.le_of_dvd (Nat.factorial_pos N)
    (product_factorial T N hs)).trans (Nat.factorial_le_pow N)
  have he : (∏ l ∈ T, (l:ℝ)^(N/l)) ≤ (N:ℝ)^N := by exact_mod_cast hprod
  have hp (l : ℕ) (hl : l ∈ T) : 0 < (l:ℝ) := by exact_mod_cast (hs l hl).pos
  have hp' (l : ℕ) (hl : l ∈ T) : 0 < (l:ℝ)^(N/l) := pow_pos (hp l hl) _
  have hlog := Real.log_le_log (prod_pos hp') he
  rw [Real.log_prod (fun l hl => (hp' l hl).ne'),Real.log_pow] at hlog
  simp only [Real.log_pow] at hlog
  have ht := theta_bound T hn.le hs (fun l h => by exact_mod_cast hhi l h)
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sum,mul_add]
  have h (l : ℕ) (hl : l ∈ T) :
      (N:ℝ)*(log (l:ℝ)/l) ≤ ((N/l:ℕ):ℝ)*log l + log l := by
    have lt := hp l hl
    have hd : (N:ℝ) ≤ (l:ℝ)*(((N/l:ℕ):ℝ)+1) := by
      exact_mod_cast (Nat.lt_mul_div_succ N (hs l hl).pos).le
    have hle : (N:ℝ)/l ≤ ((N/l:ℕ):ℝ)+1 := by
      rw [div_le_iff₀ lt,mul_comm]
      exact hd
    rw [mul_div_left_comm,← mul_one (log (l:ℝ))] 
    have hmul := mul_le_mul_of_nonneg_left hle
      (log_nonneg (by exact_mod_cast (hs l hl).one_lt.le : (1:ℝ) ≤ l))
    linarith
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib]
  linarith

noncomputable def reserve (b m : ℝ) : ℝ := (m-b-log 4)/b + log b

lemma reserve_step {b c m : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hm : m ≤ b+log 4) :
    reserve b m ≤ reserve c m := by
  have hc := hb.trans_le hbc
  have h₁ : (m-b-log 4)/b ≤ (m-b-log 4)/c := by
    rw [div_le_div_iff₀ hb hc]
    exact mul_le_mul_of_nonpos_left hbc (by linarith)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hb hc)
  rw [Real.log_div hb.ne' hc.ne'] at h₂
  unfold reserve
  rw [show (m-c-log 4)/c=(m-b-log 4)/c + b/c - 1 by field_simp; ring]
  linarith

lemma abel_sharp (T : Finset ℕ) {N : ℕ} (hN : 16 ≤ N)
    (hs : ∀ l ∈ T, Nat.Prime l) (hlo : ∀ l ∈ T, 16 < l) (hhi : ∀ l ∈ T, l ≤ N) :
    ∑ l ∈ T, (1:ℝ)/l ≤
    reserve (log N) (∑ l ∈ T, log (l:ℝ)/l) - reserve (log 16) 0 := by
  induction T using Finset.induction_on_max generalizing N with
  | empty =>
    simp only [sum_empty,sub_nonneg]
    apply reserve_step (log_pos (by norm_num))
    · exact Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    exact add_nonneg (log_nonneg (by norm_num)) (log_nonneg (by norm_num))
  | insert l T hlt ih =>
    have ha := hlo l (mem_insert_self _ _)
    have hl : 0 < log (l:ℝ) := log_pos (by exact_mod_cast (show 1 < l by omega))
    have hp : 0 < (l:ℝ) := by exact_mod_cast (show 0<l by omega)
    have hmax : ∀ i ∈ insert l T, i ≤ l := by
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact le_rfl
      exact (hlt i h).le
    have huv := hhi l (mem_insert_self _ _)
    have hstep := reserve_step hl (Real.log_le_log hp (by exact_mod_cast huv : (l:ℝ) ≤ N))
      (log_weight (by omega) _ hs hmax)
    refine le_trans ?_ (sub_le_sub_right hstep _)
    specialize ih ha.le (fun i hi => hs i (mem_insert_of_mem hi))
      (fun i hi => hlo i (mem_insert_of_mem hi)) (fun i hi => (hlt i hi).le)
    have hn : l ∉ T := fun h => (lt_irrefl _) (hlt l h)
    rw [sum_insert hn,sum_insert hn]
    refine (add_le_add_right ih _).trans ?_
    apply le_of_eq
    unfold reserve
    field_simp
    ring

lemma mertens_upper (T : Finset ℕ) {N : ℕ} (hN : 16 ≤ N)
    (hs : ∀ l ∈ T, Nat.Prime l) (hlo : ∀ l ∈ T, 16 < l) (hhi : ∀ l ∈ T, l ≤ N) :
    ∑ l ∈ T, (1:ℝ)/l ≤ log (log N) + 1/2 := by
  have h := abel_sharp T hN hs hlo hhi
  have ht := log_weight (by omega) T hs hhi
  have hn : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (show 1<N by omega))
  have hneg := div_nonpos_of_nonpos_of_nonneg
    (show (∑ l ∈ T, log (l:ℝ)/l) - log N - log 4 ≤ 0 by linarith) hn.le
  have h16 : log 16 = 4*log 2 := by rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num
  have h4 : log 4 = 2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have hlarge : 1 ≤ log (log 16) := by
    rw [Real.le_log_iff_exp_le (log_pos (by norm_num))]
    linarith [Real.exp_one_lt_d9,Real.log_two_gt_d9]
  have ratio : (0-log 16-log 4)/log 16 = -(3/2:ℝ) := by
    rw [div_eq_iff (log_pos (by norm_num : (1:ℝ)<16)).ne']
    linarith
  unfold reserve at h
  linarith



lemma square_sum (T : Finset ℕ) {a : ℕ} (ha : 14 ≤ a) (odd : a%2=0)
    (hs : ∀ l ∈ T, Nat.Prime l) (hlo : ∀ l ∈ T, a < l) :
    ∑ l ∈ T, (1:ℚ)/((l:ℚ)*l) ≤ 1/(2*a) := by
  induction T using Finset.induction_on_min generalizing a with
  | empty => simp
  | insert l T hlt ih =>
    have hn : l ∉ T := fun h => (lt_irrefl _) (hlt l h)
    have h₀ := hlo l (mem_insert_self _ _)
    have ho := ((hs l (mem_insert_self _ _)).eq_two_or_odd).resolve_left (by omega)
    have lower (i : ℕ) (hi : i ∈ T) : l+1 < i := by
      have := hlt i hi
      have := (hs i (mem_insert_of_mem hi)).eq_two_or_odd
      omega
    specialize ih (by omega : 14 ≤ l+1) (by omega) (fun i h => hs i (mem_insert_of_mem h)) lower
    rw [sum_insert hn]
    apply le_trans (add_le_add_right ih _)
    push_cast
    have hr : (a:ℚ)+1 ≤ l := by exact_mod_cast h₀
    have hp : (0:ℚ) < a := by exact_mod_cast (show 0<a by omega)
    have hl : (1:ℚ) < l := by linarith
    have ht : 1/(2*((l:ℚ)-1)) ≤ 1/(2*a) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    apply le_trans _ ht
    have : 0 < (l:ℚ)-1 := by linarith
    field_simp
    linarith



lemma log_local {l : ℕ} (hl : 16 < l) :
    -(4*(1/(l:ℝ)) + 24*(1/((l:ℝ)*l))) ≤ log (1-4/(l:ℝ)) := by
  have h : (16:ℝ) < l := by exact_mod_cast hl
  have hp : 0 < (l:ℝ) := by linarith
  have ht : 0 < 1-4/(l:ℝ) := by field_simp; linarith
  have hab := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at hab
  have aux : (1-4/(l:ℝ))⁻¹ - 1 ≤ 4*(1/(l:ℝ)) + 24*(1/((l:ℝ)*l)) := by
    apply le_of_mul_le_mul_right _ ht
    rw [sub_mul,inv_mul_cancel₀ ht.ne']
    field_simp
    linarith
  linarith

lemma high_density (T : Finset ℕ) {N : ℕ} (hN : 16 ≤ N)
    (hs : ∀ l ∈ T, Nat.Prime l) (hlo : ∀ l ∈ T, 16 < l) (hhi : ∀ l ∈ T, l ≤ N) :
    1/(27*(log N)^4) ≤ ∏ l ∈ T, (1-4/(l:ℝ)) := by
  have h := mertens_upper T hN hs hlo hhi
  have hsq := square_sum T (by decide : 14 ≤ 16) (by decide) hs hlo
  rw [← Rat.cast_le (K:=ℝ)] at hsq
  push_cast at hsq
  have hp (l : ℕ) (hl : l ∈ T) : 0 < 1 - 4/(l:ℝ) := by
    have aux : (16:ℝ) < l := by exact_mod_cast hlo l hl
    rw [sub_pos,div_lt_iff₀ (by linarith : 0 < (l:ℝ))]
    linarith
  have ht := sum_le_sum (s:=T) (fun l hl => log_local (hlo l hl))
  rw [sum_neg_distrib,sum_add_distrib,← mul_sum,← mul_sum] at ht
  have hn : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (show 1<N by omega))
  rw [← Real.log_le_log_iff (by positivity) (prod_pos hp),Real.log_prod
    (fun l hl => (hp l hl).ne'),Real.log_div (by norm_num) (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_one]
  have h27 : 3 ≤ log 27 := by
    rw [show (27:ℝ)=3^3 by norm_num,Real.log_pow]
    have : 1 ≤ log 3 := (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
    push_cast; linarith
  push_cast
  linarith

end Barycenter.Sifting
namespace Barycenter.Short
open Filter Finset Real Diagonal
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1800000
theorem regular_power (A : ℕ) {s : ℕ → ℝ}
    (pos : ∀ m : ℕ, Even m → 2 ≤ m → 1 ≤ s m)
    (mean : meanError s =O[atTop] (fun N : ℕ => (N:ℝ)^2/(log N)^A)) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ((scarce N).card:ℝ)*(log N)^A ≤ C*N := by
  obtain ⟨D,_,hD⟩ := mean.exists_pos
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hslow : ∀ᶠ N : ℕ in atTop, (48)*(log N)^2 ≤ Real.sqrt N := by
    have ho := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
    have ht := ((tendsto_const_nhds (x:=48)).mul ho).eventually
      (gt_mem_nhds (by simp : (48:ℝ)*0<1))
    filter_upwards [hcast.eventually ht,eventually_ge_atTop (1:ℕ)] with N h hN
    change 48*((Real.log N)^(2:ℝ)/(N:ℝ)^(1/2:ℝ))<1 at h
    rw [Real.rpow_two,← Real.sqrt_eq_rpow,← mul_div_assoc,
      div_lt_one (Real.sqrt_pos.mpr (by exact_mod_cast hN))] at h
    exact h.le
  refine ⟨4*D,?_⟩
  filter_upwards [hD,hslow,eventually_ge_atTop (2:ℕ)] with N hd hs hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hl : 0 < log N := log_pos (by exact_mod_cast (show 1<N by omega))

  have hpw : 6*Real.sqrt N * (log N)^2 ≤ (N:ℝ)/8 := by
    have h := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg N)
    rw [← sq,Real.sq_sqrt hn.le] at h
    linarith
  have h := scarce_estimate hN pos hpw
  rw [Real.norm_of_nonneg (by unfold meanError; positivity),Real.norm_of_nonneg (by positivity)] at hd
  have h' := h.trans hd

  rw [← mul_div_assoc D,le_div_iff₀ (by positivity)] at h'
  apply le_of_mul_le_mul_right _ hn
  linarith



end
end Barycenter.Short
namespace Barycenter.BV
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

lemma crude {x z : ℕ} (hx : 16 ≤ x) (hz : z ≤ x) :
    ∑ l∈z.primesLE, (1:ℝ)/l ≤ log (log x) + 17 := by
  let A := z.primesLE.filter fun i => 16 < i
  let B := z.primesLE.filter fun i => ¬ 16 < i
  have ht := mertens_upper A hx (fun i hi => (Nat.mem_primesLE.mp (mem_filter.mp hi).1).2)
    (fun _ hi => (mem_filter.mp hi).2) (fun _ hi => (Nat.mem_primesLE.mp (mem_filter.mp hi).1).1.trans hz)
  have hs : B ⊆ Icc 1 16 := by
    intro i hi
    exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp (mem_filter.mp hi).1).2.pos,le_of_not_gt (mem_filter.mp hi).2⟩
  have hb : ∑ l∈B,(1:ℝ)/l ≤ 16 := by
    refine (sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans ?_
    · intro i hi
      exact div_le_self (by norm_num) (by exact_mod_cast (mem_Icc.mp (hs hi)).1)
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast ((card_le_card hs).trans (by decide : (Icc 1 16 : Finset ℕ).card ≤ 16))
  rw [← sum_filter_add_sum_filter_not z.primesLE (fun i => 16 < i)]
  change ∑ l∈A,(1:ℝ)/l + ∑ l∈B,(1:ℝ)/l ≤ _
  linarith


end
end Barycenter.BV

-- TwinEuler
namespace Barycenter.Twin
open Moment Sifting Diagonal Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def omegaWeight (i : ℕ) := (15/8:ℝ)^i.primeFactorsList.length
def F (i : ℕ) := omegaWeight i / i
def G (S : Finset ℕ) := ∏ p∈S, (1-15/8/(p:ℝ))

lemma f_pos (i : ℕ) : 0 ≤ F i := by unfold F omegaWeight; positivity

lemma divide {i p : ℕ} (hi : 0 < i) (hp : p.Prime) (hd : p ∣ i) :
    F i = F (i/p) * (15/8/(p:ℝ)) := by
  have hp' := Nat.div_pos (Nat.le_of_dvd hi hd) hp.pos
  have eq := Nat.div_mul_cancel hd
  have he := (Nat.perm_primeFactorsList_mul hp'.ne' hp.ne_zero).length_eq
  rw [eq,List.length_append,Nat.primeFactorsList_prime hp,List.length_singleton] at he
  have hc : ((i/p:ℕ):ℝ)*p = i := by exact_mod_cast eq
  unfold F omegaWeight
  rw [he,pow_succ,div_mul_div_comm,hc]

lemma weighted_harmonic (S : Finset ℕ) (z : ℕ) (hs : ∀ p ∈ S, p.Prime) :
    (∑ i∈Icc 1 z,F i)*G S ≤ ∑ i ∈ units S z, F i := by
  induction S using Finset.induction_on with
  | empty => simp [G,units]
  | @insert p S hp ih =>
    have hp' := hs p (mem_insert_self _ _)
    have hp₁ := hp'.pos
    have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast hp'.two_le
    have hn : 0 ≤ 1-15/8/(p:ℝ) := by
      rw [sub_nonneg,div_le_iff₀ (by positivity),one_mul]; linarith
    specialize ih (fun i h => hs i (mem_insert_of_mem h))
    let A := units S z
    let D := A.filter fun i => p ∣ i
    have hm (i : ℕ) (hi : i ∈ D) : i/p ∈ A := by
      obtain ⟨hi,hd⟩ := mem_filter.mp hi
      obtain ⟨hi,hok⟩ := mem_filter.mp hi
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
      have h₃ := Nat.le_of_dvd h₁ hd
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos h₃ hp₁,(Nat.div_le_self _ _).trans h₂⟩,?_⟩
      exact fun l hl hd' => hok l hl (dvd_trans hd' (Nat.div_dvd_of_dvd hd))
    have inj : Set.InjOn (fun i : ℕ => i/p) D := by
      intro i hi j hj h
      exact (Nat.div_mul_cancel (mem_filter.mp hi).2).symm.trans
        ((congrArg (fun k : ℕ => k*p) h).trans (Nat.div_mul_cancel (mem_filter.mp hj).2))
    have hD : ∑ i ∈ D, F i ≤ (∑ i ∈ A, F i)*(15/8/p) := by
      let B := D.image fun i => i/p
      have sub : B ⊆ A := image_subset_iff.mpr hm
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg sub (f:= fun i : ℕ => F i)
          (fun _ _ _ => f_pos _)) (by positivity))
      unfold B
      rw [sum_image inj,sum_mul]
      refine sum_le_sum fun i hi => ?_
      exact (divide (mem_Icc.mp (mem_filter.mp (mem_filter.mp hi).1).1).1 hp' (mem_filter.mp hi).2).le
    have eq : units (insert p S) z = A.filter (fun i => ¬ p ∣ i) := by
      ext i; simp only [A,units,mem_filter,forall_mem_insert]; tauto
    have hd := sum_filter_add_sum_filter_not A (fun i => p ∣ i) (fun i : ℕ => F i)
    rw [eq]
    unfold G
    rw [prod_insert hp,← mul_assoc,mul_right_comm]
    refine (mul_le_mul_of_nonneg_right ih hn).trans ?_
    change (∑ i ∈ A, F i)*(1-15/8/p) ≤ _
    unfold D at hD
    linarith


lemma unit_upper (z : ℕ) : (∑ i∈Icc 1 z,F i)*G z.primesLE ≤ 1 := by
  have h := weighted_harmonic z.primesLE z (fun _ hi => (Nat.mem_primesLE.mp hi).2)
  have hs : units z.primesLE z ⊆ {1} := by
    intro i hi
    obtain ⟨hi,hg⟩ := mem_filter.mp hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    apply mem_singleton.mpr
    by_contra ne
    exact hg i.minFac (Nat.mem_primesLE.mpr ⟨(Nat.minFac_le hl).trans hu,Nat.minFac_prime ne⟩)
      (Nat.minFac_dvd _)
  refine h.trans ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => f_pos _)).trans ?_)
  simp [F,omegaWeight]

end
end Barycenter.Twin

-- TwinLimit
namespace Barycenter.Twin
open Moment Sifting Diagonal Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def surcharge (i : ℕ) : ℝ := 2*(1/(i:ℝ)) + if i<32 then 15 else 0

lemma log_charge {i : ℕ} (hp : Nat.Prime i) :
    1 ≤ exp (surcharge i) * (1-15/8/(i:ℝ)) := by
  have ht : (2:ℝ) ≤ i := by exact_mod_cast hp.two_le
  have h₀ : 0 < (i:ℝ) := by linarith
  have hd : 0 ≤ 1-15/8/(i:ℝ) := by
    rw [sub_nonneg,div_le_iff₀ h₀]
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hd)
  unfold surcharge
  split
  next h =>
    have he : 1/16 ≤ 1-15/8/(i:ℝ) := by
      rw [le_sub_comm,div_le_iff₀ h₀]
      linarith
    nlinarith [show 0 ≤ 1/(i:ℝ) by positivity]
  next h =>
    have he : (32:ℝ) ≤ i := by exact_mod_cast le_of_not_gt h
    field_simp
    linarith

lemma product_weight {m : ℕ} (hm : 16 ≤ m) :
    (∑ i∈Icc 1 m,F i) ≤ exp 514 * (log m)^2 := by
  have hl : 0 < log m := log_pos (by exact_mod_cast (show 1 < m by omega))
  have hu : ∑ i∈m.primesLE,surcharge i ≤ 514+2*log (log m) := by
    unfold surcharge
    rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul]
    have hs : m.primesLE.filter (fun i => i<32) ⊆ range 32 :=
      fun i hi => mem_range.mpr (mem_filter.mp hi).2
    have hc : ((m.primesLE.filter (fun i => i<32)).card:ℝ) ≤ 32 :=
      by exact_mod_cast (card_le_card hs).trans_eq (card_range _)
    linarith [BV.crude hm le_rfl]
  have hp : 1 ≤ exp (∑ i∈m.primesLE,surcharge i) * G m.primesLE := by
    unfold G
    rw [Real.exp_sum,← prod_mul_distrib]
    exact one_le_prod₀ (fun i hi => log_charge (Nat.mem_primesLE.mp hi).2)
  have hh := mul_le_mul_of_nonneg_left hp (sum_nonneg (s:=Icc 1 m) (fun i _ => f_pos i))
  have h₂ := mul_le_mul_of_nonneg_left (unit_upper m) (Real.exp_pos (∑ i∈m.primesLE,surcharge i)).le
  have he := Real.exp_le_exp.mpr hu
  rw [Real.exp_add,show (2:ℝ)=(↑(2:ℕ):ℝ) by norm_num,Real.exp_nat_mul (log (log m)) 2,Real.exp_log hl] at he
  linarith

def excess (m : ℕ) := (Icc 1 m).filter fun i => (log m)^5 < omegaWeight i
def rejected (m : ℕ) := insert 0 (insert 1 (excess m))

lemma excess_mass {m : ℕ} (hm : 16 ≤ m) :
    ((excess m).card:ℝ)*(log m)^3 ≤ exp 514 * m := by
  have hl : 0 < log m := log_pos (by exact_mod_cast (show 1 < m by omega))
  have h (i : ℕ) (hi : i∈excess m) : (log m)^5 ≤ F i*m := by
    obtain ⟨hi,hv⟩ := mem_filter.mp hi
    have hp := mem_Icc.mp hi
    refine hv.le.trans ?_
    unfold F
    have h₀ : (0:ℝ)< i := by exact_mod_cast hp.1
    rw [div_mul_eq_mul_div,le_div_iff₀ h₀]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hp.2) (by unfold omegaWeight; positivity)
  have hs := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,← sum_mul] at hs
  have hu := sum_le_sum_of_subset_of_nonneg (show excess m ⊆ Icc 1 m from filter_subset _ _)
    (fun i _ _ => f_pos i)
  apply le_of_mul_le_mul_right _ (pow_pos hl 2)
  linarith [mul_le_mul_of_nonneg_right (hu.trans (product_weight hm)) (Nat.cast_nonneg (α:=ℝ) m)]

end
end Barycenter.Twin

-- TwinTwo
namespace Barycenter.Twin
open Moment Sifting Diagonal Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def normal (m i : ℕ) := 1 < i ∧ (i.primeFactorsList.length:ℝ) ≤ 8*log (log m)

lemma normal_of {m i : ℕ} (_hm : 16 ≤ m) (hi : i ≤ m) (hr : i ∉ rejected m) :
    normal m i := by
  have hh : 1 < i := by
    by_contra! h
    interval_cases i <;> simp [rejected] at hr
  have h : omegaWeight i ≤ (log m)^5 := le_of_not_gt (fun he =>
    hr (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hi⟩,he⟩))))
  have hp : 0 < omegaWeight i := by unfold omegaWeight; positivity
  have he := Real.log_le_log hp h
  unfold omegaWeight at he
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat] at he
  have hl : 5/8 ≤ log (15/8) := by
    rw [show (15/8:ℝ)=3*5/2^3 by norm_num,Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Nat.cast_ofNat]
    linarith [Real.log_three_gt_d9,Real.log_five_gt_d9,Real.log_two_lt_d9]
  exact ⟨hh,by linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) i.primeFactorsList.length)]⟩

lemma rejected_small :
    ∀ᶠ m : ℕ in atTop, 256*(rejected m).card*(log m)^2 < (m:ℝ) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hg.eventually_gt_atTop (256*(exp 514+2)),
    eventually_ge_atTop (16:ℕ),(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      ((isLittleO_log_rpow_rpow_atTop (3:ℝ) zero_lt_one).tendsto_div_nhds_zero.eventually
        (gt_mem_nhds zero_lt_one))] with m hl hm hs
  change 256*(exp 514+2) < log m at hl
  have hp : 0 < log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  change (log m)^(3:ℝ)/(m:ℝ)^(1:ℝ) < 1 at hs
  rw [Real.rpow_one,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    div_lt_one (by positivity)] at hs
  have hc : ((rejected m).card:ℝ) ≤ (excess m).card+1+1 := by
    exact_mod_cast (card_insert_le 0 (insert 1 (excess m))).trans (Nat.succ_le_succ (card_insert_le 1 _))
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith [excess_mass hm,mul_le_mul_of_nonneg_right hc (pow_nonneg hp.le 3),
    mul_lt_mul_of_pos_right hl (by positivity : (0:ℝ)< m)]

lemma pick_two {m N y : ℕ} (hm : 16 ≤ m) (hn : m≤4*N) (hn' : N ≤ m)
    (ht : 4*N ≤ 3*y) (hy : m ≤ 2*y) (hy' : 2*y ≤ 3*m)
    (small : 256*(rejected m).card*(log m)^2 < (m:ℝ))
    (rich : ¬ Thin N y) :
    ∃ q r, q < m ∧ r < m ∧ q ≠ r ∧ Mid m q ∧ q+r=y ∧ q.Prime ∧ r.Prime ∧
      normal m (m-q) ∧ normal m (m-r) := by
  let A := heads N y
  let B := A.filter fun i => m-i∈rejected m
  let C := A.filter fun i => m-(y-i)∈rejected m
  have info (i : ℕ) (hi : i∈A) : i ≤ N ∧ y-i ≤ N ∧ i ≤ y ∧ y < 2*i ∧ i.Prime ∧ (y-i).Prime := by
    obtain ⟨h,h₁,h₂,h₃⟩ := mem_filter.mp hi
    have := mem_Icc.mp h
    have := h₃.two_le
    exact ⟨by omega,by omega,by omega,h₁,h₂,h₃⟩
  have hb : B.card ≤ (rejected m).card := by
    apply card_le_card_of_injOn (fun i => m-i) (fun _ h => (mem_filter.mp h).2)
    intro i hi j hj eq
    have := info i (mem_filter.mp hi).1
    have := info j (mem_filter.mp hj).1
    dsimp at eq
    omega
  have hc : C.card ≤ (rejected m).card := by
    apply card_le_card_of_injOn (fun i => m-(y-i)) (fun _ h => (mem_filter.mp h).2)
    intro i hi j hj eq
    have := info i (mem_filter.mp hi).1
    have := info j (mem_filter.mp hj).1
    dsimp at eq
    omega
  have he : ¬ A ⊆ B∪C := by
    intro h
    have hcard := (card_le_card h).trans (card_union_le B C)
    have Ha : (A.card:ℝ) ≤ 2*(rejected m).card :=
      by exact_mod_cast (show A.card ≤ 2*(rejected m).card by omega)
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
    have hs := Real.log_le_log (by linarith : 0<(N:ℝ)) (by exact_mod_cast hn' : (N:ℝ) ≤ m)
    have h₀ := pow_le_pow_left₀ (Real.log_nonneg hN) hs 2
    have hr : (N:ℝ) ≤ 16*A.card*(log N)^2 := le_of_not_gt rich
    have hh : (m:ℝ) ≤ 4*N := by exact_mod_cast hn
    linarith [mul_le_mul Ha h₀ (sq_nonneg _) (by positivity),
      show 0 ≤ ((rejected m).card:ℝ)*(log m)^2 by positivity]
  obtain ⟨i,hi,hd⟩ := not_subset.mp he
  obtain ⟨hl,hu,hv,h₂,hp,hp'⟩ := info i hi
  have n₁ := normal_of hm (Nat.sub_le m i) (fun h => hd (mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)))
  have n₂ := normal_of hm (Nat.sub_le m (y-i)) (fun h => hd (mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)))
  have hq := n₁.1
  have hr := n₂.1
  by_cases h : y≤ m
  · exact ⟨i,y-i,by omega,by omega,by omega,by unfold Mid; omega,by omega,hp,hp',n₁,n₂⟩
  exact ⟨y-i,i,by omega,by omega,by omega,by unfold Mid; omega,by omega,hp',hp,n₂,n₁⟩

end
end Barycenter.Twin

-- TwinCover
namespace Barycenter.Twin
open Moment Sifting Diagonal Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

open AnalyticNumberTheory.AdditiveNumberTheory
def boxes := Icc (16:ℕ) 48
def scale (m i : ℕ) := i*m/48
def holes (m : ℕ) := boxes.biUnion fun i => scarce (scale m i)
def admitted (m y : ℕ) := ∃ q r, q < m ∧ r < m ∧ q ≠ r ∧ Mid m q ∧ q+r=y ∧ q.Prime ∧ r.Prime ∧
      normal m (m-q) ∧ normal m (m-r)

lemma scale_bounds {m i : ℕ} (hm : 256 ≤ m) (hi : i∈boxes) :
    m ≤ 4*scale m i ∧ scale m i ≤ m := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
  have := Nat.mul_le_mul_right m h₁
  have := Nat.mul_le_mul_right m h₂
  unfold scale
  omega

lemma locating {m y : ℕ} (hm : 256 ≤ m) (hl : m ≤ 2*y) (hu : 2*y ≤ 3*m) :
    ∃ i∈boxes, 4*scale m i ≤ 3*y ∧ 2*y ≤ 3*scale m i := by
  by_cases hy : 4*m ≤ 3*y
  · exact ⟨48,by unfold boxes; decide,by unfold scale; omega,by unfold scale; omega⟩
  let i := 36*y/m
  have ha : i*m ≤ 36*y := Nat.div_mul_le_self _ _
  have hb : 36*y < i*m+m := by
    have hmod := Nat.mod_lt (36*y) (by omega : 0< m)
    have he := Nat.mod_add_div (36*y) m
    rw [mul_comm m] at he
    unfold i
    omega
  have hi : i∈boxes := by
    apply mem_Icc.mpr
    constructor
    · by_contra! h
      have := Nat.mul_le_mul_right m (show i≤15 by omega)
      omega
    by_contra! h
    have := Nat.mul_le_mul_right m h
    rw [Nat.succ_mul] at this
    omega
  exact ⟨i,hi,by unfold scale; omega,by unfold scale; omega⟩

theorem outside :
    ∀ᶠ m : ℕ in atTop, ∀ y : ℕ, m ≤ 2*y → 2*y ≤ 3*m → Even y →
      y∉holes m → admitted m y := by
  filter_upwards [rejected_small,eventually_ge_atTop (256:ℕ)] with m hs hm y hl hu he hoe
  obtain ⟨i,hi,ha,hb⟩ := locating hm hl hu
  obtain ⟨h₀,h₁⟩ := scale_bounds hm hi
  apply pick_two (by omega) h₀ h₁ ha hl hu hs
  intro ht
  apply hoe
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,he,ha,hb,ht⟩⟩

theorem exceptions (A : ℕ) :
    ∀ᶠ m : ℕ in atTop, ((holes m).card:ℝ)*(log m)^A ≤ m := by
  obtain ⟨C,hC⟩ := Short.regular_power (A+1) (fun _ => one_le_goldbachBinarySingularSeries_of_even)
    (s:=goldbachBinarySingularSeries) (Window.goldbachBinaryWeighted_mean_isBigO (A+1))
  let K := max C 1
  have hp : 0<K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨a,ha⟩ := eventually_atTop.1 hC
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (256:ℕ),eventually_ge_atTop (4*a),
    hl.eventually_ge_atTop (boxes.card*(2:ℝ)^(A+1)*K)] with m hm hw hlarge
  have hlog : 0 < log m := Real.log_pos (by exact_mod_cast (show 1< m by omega))
  have bound (i : ℕ) (hi : i∈boxes) :
      ((scarce (scale m i)).card:ℝ)*(log m)^(A+1) ≤ 2^(A+1)*K*m := by
    let N := scale m i
    obtain ⟨hb,hb'⟩ := scale_bounds hm hi
    have hn : (1:ℝ)<N := by unfold N; exact_mod_cast (show 1 < scale m i by omega)
    have h := ha N (by unfold N; omega)
    have hu : (N:ℝ)≤ m := by unfold N; exact_mod_cast hb'
    have hs : (m:ℝ) ≤ (N:ℝ)^2 := by
      have hh : m ≤ 4*N := hb
      exact_mod_cast (show m≤N^2 by nlinarith)
    have h₂ := Real.log_le_log (by positivity) hs
    rw [Real.log_pow,Nat.cast_ofNat] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog.le h₂ (A+1))
      (Nat.cast_nonneg (α:=ℝ) (scarce N).card)
    rw [mul_pow,← mul_assoc,mul_right_comm] at h₃
    have h₄ := (h.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Nat.cast_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hu hp.le)
    exact h₃.trans ((mul_le_mul_of_nonneg_right h₄ (by positivity)).trans_eq (by ring))
  have hs := sum_le_sum bound
  rw [← sum_mul,sum_const,nsmul_eq_mul] at hs
  have ht : ((holes m).card:ℝ) ≤ ∑ i∈boxes, ((scarce (scale m i)).card:ℝ) := by
    exact_mod_cast (card_biUnion_le (s:=boxes) (t:=fun i => scarce (scale m i)))
  change (boxes.card:ℝ)*2^(A+1)*K ≤ log m at hlarge
  apply le_of_mul_le_mul_right _ hlog
  rw [mul_assoc,← pow_succ]
  exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans
    (hs.trans (by linarith [mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg (α:=ℝ) m)]))

end
end Barycenter.Twin

-- TwinEvery
namespace Barycenter.Twin
open Moment Sifting Diagonal Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def rim (n : ℕ) := Icc (n/4) (n/4+3) ∪ Icc (3*n/4-3) (3*n/4)
def goals := (range 2) ×ˢ (range 7)
def target (p e j : ℕ) := 4*p + 2*e + 2*j - 6
def obstructions (n : ℕ) := rim n ∪ goals.biUnion (fun a =>
    (range n).filter (fun p => target p a.1 a.2 ∈ holes (2*n+2*a.1) ∧ Mid n p))

lemma size_obstructions {n : ℕ} (hn : 256 ≤ n) :
    (obstructions n).card ≤ 8+14*((holes (2*n)).card + (holes (2*n+2)).card) := by
  have h₀ : (rim n).card ≤ 8 := by
    refine (card_union_le _ _).trans ?_
    rw [Nat.card_Icc,Nat.card_Icc]
    omega
  let S := holes (2*n) ∪ holes (2*n+2)
  let P := fun a : ℕ × ℕ =>
    (range n).filter (fun p => target p a.1 a.2 ∈ holes (2*n+2*a.1) ∧ Mid n p)
  have h (a : ℕ×ℕ) (ha : a∈goals) : (P a).card ≤ (holes (2*n)).card + (holes (2*n+2)).card := by
    refine le_trans (b:=S.card) ?_ (card_union_le _ _)
    apply card_le_card_of_injOn (fun p => target p a.1 a.2)
    · intro p hp
      have he := mem_range.mp (mem_product.mp ha).1
      have hd := (mem_filter.mp hp).2.1
      rcases (show a.1 = 0 ∨ a.1 = 1 by omega) with e|e
      · rw [e] at hd ⊢
        exact mem_union_left _ (by simpa using hd)
      rw [e] at hd ⊢
      exact mem_union_right _ (by simpa using hd)
    intro p hp r hr eq
    have hp' := (mem_filter.mp hp).2.2.1
    have hr' := (mem_filter.mp hr).2.2.1
    dsimp only [target] at eq
    omega
  have hs := (card_biUnion_le (s:=goals) (t:=P)).trans (sum_le_sum h)
  rw [sum_const,smul_eq_mul,show goals.card=14 by unfold goals; simp] at hs
  exact (card_union_le _ _).trans (Nat.add_le_add h₀ hs)

lemma slow (A : ℕ) : ∀ᶠ n : ℕ in atTop, (log n)^A ≤ (n:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (A:ℝ) zero_lt_one).tendsto_div_nhds_zero
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (h.eventually (gt_mem_nhds zero_lt_one)),
    eventually_ge_atTop (1:ℕ)] with n h₀ hn
  change log (n:ℝ)^(A:ℝ)/(n:ℝ)^(1:ℝ) < 1 at h₀
  rw [Real.rpow_one,Real.rpow_natCast,div_lt_one (by positivity)] at h₀
  exact h₀.le

theorem negligible (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((obstructions n).card:ℝ)*(log n)^A ≤ n := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (exceptions (A+1))
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [slow (A+1),eventually_ge_atTop a,eventually_ge_atTop (256:ℕ),
    hg.eventually_ge_atTop 100] with n hs hw hn hL
  change 100 ≤ log n at hL
  have hl : 0< log n := by linarith
  have h (m : ℕ) (hm : n ≤ m) (hu : m ≤ 3*n) :
      ((holes m).card:ℝ)*(log n)^(A+1) ≤ 3*n := by
    have hb := Real.log_le_log (by positivity : 0 < (n:ℝ)) (by exact_mod_cast hm : (n:ℝ) ≤ m)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hb (A+1)) (Nat.cast_nonneg _)).trans ?_
    exact (ha m (by omega)).trans (by exact_mod_cast hu)
  have ho : ((obstructions n).card:ℝ) ≤ 8+14*((holes (2*n)).card + ((holes (2*n+2)).card:ℝ)) :=
    by exact_mod_cast size_obstructions hn
  apply le_of_mul_le_mul_right _ hl
  rw [mul_assoc,← pow_succ]
  linarith [mul_le_mul_of_nonneg_right ho (pow_nonneg hl.le (A+1)),
    h (2*n) (by omega) (by omega),h (2*n+2) (by omega) (by omega),
    mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) n),Nat.cast_nonneg (α:=ℝ) n]

theorem simultaneous :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, Mid n p → p∉obstructions n →
      ∀ e j : ℕ, e ≤ 1 → j ≤ 6 → admitted (2*n+2*e) (target p e j) := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp outside
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop (256:ℕ)] with n hw hn p hm hp e j he hj
  have hr : p ∉ rim n := fun h => hp (mem_union_left _ h)
  simp only [rim,mem_union,mem_Icc] at hr
  have hh := hm
  unfold Mid at hh
  refine ha (2*n+2*e) (by omega) (target p e j) (by unfold target; omega)
    (by unfold target; omega) (by rw [Nat.even_iff]; unfold target; omega) ?_
  intro h
  apply hp
  apply mem_union_right
  exact mem_biUnion.mpr ⟨(e,j),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
    mem_filter.mpr ⟨mem_range.mpr (by omega),h,hm⟩⟩

end
end Barycenter.Twin

#print axioms Barycenter.Twin.pick_two
#print axioms Barycenter.Twin.outside
#print axioms Barycenter.Twin.exceptions
#print axioms Barycenter.Twin.negligible
#print axioms Barycenter.Twin.simultaneous
