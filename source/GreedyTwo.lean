-- Greedy selection from arbitrary finite indexed families.
-- Only the cardinality and primality of supports matter here.
import Mathlib

namespace Barycenter.AvoidTwo
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

variable {ι : Type*}

theorem greedy_general (I : Finset ι) (r : ℕ) (P : ι → ℕ → Prop) (F : ι → ℕ → Finset ℕ)
    (hF : ∀ i∈I, ∀ q, P i q → (F i q).card ≤ r ∧ ∀ l∈F i q,l.Prime)
    (h : ∀ i∈I, ∀ B : Finset ℕ, (∀ l∈B,l.Prime) → B.card ≤ r*I.card →
      ∃ q, P i q ∧ Disjoint (F i q) B) :
    ∃ f : ι → ℕ, (∀ i∈I,P i (f i)) ∧
      ∀ i∈I,∀ j∈I,i≠j → Disjoint (F i (f i)) (F j (f j)) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert i I hi ih =>
    have hi' : I ⊆ insert i I := subset_insert _ _
    obtain ⟨f,hg,hd⟩ := ih (fun a ha => hF a (hi' ha)) (fun a ha B hb hc =>
      h a (hi' ha) B hb (hc.trans (Nat.mul_le_mul_left _ (card_le_card hi'))))
    let B := I.biUnion fun a => F a (f a)
    have hp (l : ℕ) (hl : l∈B) : l.Prime := by
      obtain ⟨a,ha,h₁⟩ := mem_biUnion.mp hl
      exact (hF a (hi' ha) _ (hg a ha)).2 _ h₁
    have hb : B.card ≤ r*(insert i I).card := by
      have h₁ : (∑ a∈I,(F a (f a)).card) ≤ ∑ _a∈I,r :=
        sum_le_sum fun a ha => (hF a (hi' ha) _ (hg a ha)).1
      rw [sum_const,smul_eq_mul,mul_comm] at h₁
      exact (card_biUnion_le.trans h₁).trans (Nat.mul_le_mul_left _ (card_le_card hi'))
    obtain ⟨q,hq,hq'⟩ := h i (mem_insert_self _ _) B hp hb
    have hd' (a : ι) (ha : a∈I) : Disjoint (F i q) (F a (f a)) :=
      disjoint_of_subset_right (show F a (f a) ⊆ B from fun _ hh =>
        mem_biUnion.mpr ⟨a,ha,hh⟩) hq'
    have hn (a : ι) (ha : a∈I) : a≠i := fun he => hi (he ▸ ha)
    refine ⟨fun a => if a=i then q else f a,?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · simpa using hq
      simpa only [ite_eq_right (hn a ha)] using hg a ha
    intro a ha b hb hab
    rcases mem_insert.mp ha with ha|ha
    · subst a
      have hb' := (mem_insert.mp hb).resolve_left hab.symm
      simpa only [ite_true,ite_eq_right (hn b hb')] using hd' b hb'
    rcases mem_insert.mp hb with hb|hb
    · subst b
      simpa only [ite_true,ite_eq_right (hn a ha)] using (hd' a ha).symm
    simpa only [ite_eq_right (hn a ha),ite_eq_right (hn b hb)] using hd a ha b hb hab

theorem greedy (I : Finset ι) (P : ι → ℕ → Prop) (F : ι → ℕ → Finset ℕ)
    (hF : ∀ i∈I, ∀ q, P i q → (F i q).card ≤ 5 ∧ ∀ l∈F i q,l.Prime)
    (h : ∀ i∈I, ∀ B : Finset ℕ, (∀ l∈B,l.Prime) → B.card ≤ 5*I.card →
      ∃ q, P i q ∧ Disjoint (F i q) B) :
    ∃ f : ι → ℕ, (∀ i∈I,P i (f i)) ∧
      ∀ i∈I,∀ j∈I,i≠j → Disjoint (F i (f i)) (F j (f j)) :=
  greedy_general I 5 P F hF h

theorem greedy_repeat (I : Finset ι) (k : ι → ℕ) (P : ι → ℕ → Prop) (F : ι → ℕ → Finset ℕ)
    (hF : ∀ i∈I, ∀ q, P i q → (F i q).card ≤ 5 ∧ ∀ l∈F i q,l.Prime)
    (h : ∀ i∈I, ∀ B : Finset ℕ, (∀ l∈B,l.Prime) → B.card ≤ 5*(∑ i∈I,k i) →
      ∃ q, P i q ∧ Disjoint (F i q) B) :
    ∃ f : ι → ℕ → ℕ, (∀ i∈I,∀ a < k i,P i (f i a)) ∧
      ∀ i∈I,∀ a < k i,∀ j∈I,∀ b < k j,(i≠j ∨ a≠b) →
        Disjoint (F i (f i a)) (F j (f j b)) := by
  let J : Finset (Σ _i : ι, ℕ) := I.sigma (fun i => range (k i))
  have hc : J.card = ∑ i∈I,k i := by simp [J]
  have hm (i : ι) (hi : i∈I) (a : ℕ) (ha : a < k i) : (⟨i,a⟩ : Σ _i : ι, ℕ)∈J :=
    mem_sigma.mpr ⟨hi,mem_range.mpr ha⟩
  obtain ⟨g,hg,hd⟩ := greedy J (fun x => P x.1) (fun x => F x.1)
    (fun x hx => hF _ (mem_sigma.mp hx).1)
    (fun x hx B hb hu => h _ (mem_sigma.mp hx).1 B hb (by rwa [hc] at hu))
  refine ⟨fun i a => g ⟨i,a⟩,fun i hi a ha => hg _ (hm i hi a ha),?_⟩
  intro i hi a ha j hj b hb hv
  apply hd _ (hm i hi a ha) _ (hm j hj b hb)
  intro he
  rcases hv with hv|hv
  · exact hv (congrArg Sigma.fst he)
  exact hv (congrArg (fun x : Σ _i : ι, ℕ => x.2) he)

#print axioms greedy_general
#print axioms greedy
#print axioms greedy_repeat
end Barycenter.AvoidTwo
