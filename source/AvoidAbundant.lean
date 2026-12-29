-- Many witnesses after imposing arbitrary forbidden prime sets.
import AvoidBudget
import AbundantTwo
namespace Barycenter.AvoidTwo
open Finset Filter Real BranchTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {t m y q l : ℕ} {S U : Finset ℕ}


open Triple

theorem fraction {L : ℝ} (ht : 1 ≤ t) (hl : 0 < L) (hm : m ≤ 20*t)
    (hs : ∀ l∈S,l.Prime) (hb : budget t S L) (hU : U ⊆ tickets t m y)
    (h : (t:ℝ) ≤ U.card*L) :
    7 * U.card + 8 ≤ 8 * (retained m y S U).card ∧
    7 * (t:ℝ) < 8 * (retained m y S U).card * L := by
  have he := removal_budget ht hl.le hm hs hb hU
  have hh : ((U \ retained m y S U).card:ℝ) + (retained m y S U).card = U.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show retained m y S U ⊆ U from filter_subset _ _)
  have hv : 7 * (U.card:ℝ) + 8 ≤ 8 * (retained m y S U).card := by
    apply le_of_mul_le_mul_right _ hl
    linarith only [he,h,congrArg (· * L) hh]
  exact ⟨by exact_mod_cast hv,by linarith only [hl,h,mul_le_mul_of_nonneg_right hv hl.le]⟩

def abundanceBudget (t : ℕ) (S : Finset ℕ) :=
  budget t S (2000000000000 * (log t)^4)

def cleanTickets (t m y : ℕ) (S : Finset ℕ) :=
  retained m y S (AbundantTwo.tickets t m y)

lemma clean_count (ht : 2 ≤ t) (hm : m ≤ 20*t)
    (h : (t:ℝ) < 2000000000000*((AbundantTwo.tickets t m y).card:ℝ)*(log t)^4)
    (hs : ∀ l∈S,l.Prime) (hb : abundanceBudget t S) :
    7 * (AbundantTwo.tickets t m y).card + 8 ≤ 8 * (cleanTickets t m y S).card ∧
    7 * (t:ℝ) < 16000000000000*((cleanTickets t m y S).card:ℝ)*(log t)^4 := by
  have hl : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  have h' : (t:ℝ) ≤ (AbundantTwo.tickets t m y).card*(2000000000000 * (log t)^4) := by
    linarith only [h]
  have hh : AbundantTwo.tickets t m y ⊆ tickets t m y := Subset.refl _
  have hd := fraction (L:=2000000000000*(log t)^4) (by omega : 1 ≤ t) (by positivity) hm hs hb hh h'
  unfold cleanTickets
  exact ⟨hd.1,by linarith only [hd.2]⟩

lemma abundance_budget :
    ∀ᶠ t : ℕ in atTop, ∀ S : Finset ℕ, S.card^13 ≤ t → abundanceBudget t S :=
  budget_automatic 2000000000000 (by norm_num) 4

def admissible (t : ℕ) (S : Finset ℕ) :=
  (∀ l∈S,l.Prime) ∧ (S.card^13 ≤ t ∨ abundanceBudget t S)

theorem simultaneous (A : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      ((AbundantTwo.excluded t).card:ℝ)*(log t)^A ≤ (actual t).card ∧
      ((AbundantTwo.excluded t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 ∧
      ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉AbundantTwo.excluded t →
      ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
      ((2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*p+2*e+2*j-6)%3) →
      ∀ S : Finset ℕ, admissible t S →
      7 * (t:ℝ) <
         16000000000000*((cleanTickets t (2*n+2*e) (4*p+2*e+2*j-6) S).card:ℝ)*(log t)^4 := by
  filter_upwards [AbundantTwo.many_two A,abundance_budget,eventually_ge_atTop (2:ℕ)]
    with t ha hb ht
  refine ⟨ha.1,ha.2.1,fun n p hn hn' hc hE e j he hj hg S hS => ?_⟩
  have hh := ha.2.2 n p hn hn' hc hE e j he hj hg
  exact (clean_count ht (by omega : 2*n+2*e ≤ 20*t) hh hS.1 (hS.2.elim (hb S) id)).2

theorem near (A : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      ((AbundantTwo.excluded t).card:ℝ)*(log t)^A ≤ (actual t).card ∧
      ((AbundantTwo.excluded t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 ∧
      ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉AbundantTwo.excluded t →
      ∀ e : ℕ, e ≤ 1 → ∃ y, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*n+2*e)%3=y%3 ∧
      ∀ S : Finset ℕ, admissible t S →
      7 * (t:ℝ) < 16000000000000*((cleanTickets t (2*n+2*e) y S).card:ℝ)*(log t)^4 := by
  filter_upwards [AbundantTwo.many_near A,abundance_budget,eventually_ge_atTop (2:ℕ)]
    with t ha hb ht
  refine ⟨ha.1,ha.2.1,fun n p hn hn' hc hE e he => ?_⟩
  obtain ⟨y,hy,hm,hh⟩ := ha.2.2 n p hn hn' hc hE e he
  exact ⟨y,hy,hm,fun S hS =>
    (clean_count ht (by omega : 2*n+2*e ≤ 20*t) hh hS.1 (hS.2.elim (hb S) id)).2⟩

#print axioms fraction
#print axioms clean_count
#print axioms simultaneous
#print axioms near
end
end Barycenter.AvoidTwo
