import TowerResidues
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {P S : Finset ℕ} {N J r T D m p d x : ℕ} {F : ∀ p : ℕ,Finset (ZMod p)}

def clash (E : Finset (ZMod p)) :=
  ((E ×ˢ E).image fun ab : ZMod p × ZMod p => (ab.1-ab.2)*(2:ZMod p)⁻¹) ∪
    ((E.image fun a : ZMod p => a-1) ∪ (E.image fun a : ZMod p => 1-a))

def nextClasses (E : Finset (ZMod p)) (d : ℕ) :=
  insert 0 ((E.image fun a : ZMod p => (a-1-d)*(2:ZMod p)⁻¹) ∪ (E.image fun a : ZMod p => (a-1+d)*(2:ZMod p)⁻¹))

lemma clash_size (E : Finset (ZMod p)) :
    (clash E).card ≤ E.card*E.card+2*E.card := by
  unfold clash
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact card_image_le.trans (card_product _ _).le
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

lemma odd_modulus (_hp : p.Prime) (hp' : 2 < p) : (2:ZMod p) ≠ 0 := by
  have hd : ¬p∣2 := fun h => hp'.not_ge (Nat.le_of_dvd (by decide) h)
  simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff _ _).mp hd

lemma next_size (hp : p.Prime) (hp' : 2 < p) {E : Finset (ZMod p)}
    (hd : (d:ZMod p)∉clash E) :
    (nextClasses E d).card = 2*E.card+1 := by
  let : Fact (p.Prime) := ⟨hp⟩
  have ht := odd_modulus hp hp'
  let f := fun a : ZMod p => (a-1-d)*(2:ZMod p)⁻¹
  let g := fun a : ZMod p => (a-1+d)*(2:ZMod p)⁻¹
  have hf : Function.Injective f := by
    intro a b h
    have he : a-1-d=b-1-d := mul_right_cancel₀ (inv_ne_zero ht) h
    linear_combination he
  have hg : Function.Injective g := by
    intro a b h
    have he : a-1+d=b-1+d := mul_right_cancel₀ (inv_ne_zero ht) h
    linear_combination he
  have hi : Disjoint (E.image f) (E.image g) := by
    refine disjoint_left.mpr ?_
    intro y hy hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨b,hb,he⟩ := mem_image.mp hz
    have hh : b-1+d=a-1-d := mul_right_cancel₀ (inv_ne_zero ht) he
    apply hd
    refine mem_union.mpr (.inl (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,?_⟩))
    rw [←div_eq_mul_inv]
    apply (div_eq_iff ht).mpr
    change a-b=d*(2:ZMod p)
    linear_combination -hh
  have hz : 0∉E.image f ∪ E.image g := by
    intro h
    apply hd
    refine mem_union.mpr (.inr (mem_union.mpr ?_))
    rcases mem_union.mp h with h|h
    · obtain ⟨a,ha,he⟩ := mem_image.mp h
      have hh : a-1-d=0* (2:ZMod p) := (div_eq_iff ht).mp (by rw [div_eq_mul_inv]; exact he)
      exact .inl (mem_image.mpr ⟨a,ha,by linear_combination hh⟩)
    obtain ⟨a,ha,he⟩ := mem_image.mp h
    have hh : a-1+d=0* (2:ZMod p) := (div_eq_iff ht).mp (by rw [div_eq_mul_inv]; exact he)
    exact .inr (mem_image.mpr ⟨a,ha,by linear_combination -hh⟩)
  change (insert 0 (E.image f ∪ E.image g)).card = _
  rw [card_insert_of_notMem hz,card_union_of_disjoint hi,card_image_of_injective E hf,
    card_image_of_injective E hg,two_mul]
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {P S : Finset ℕ} {N J r T D m p d x : ℕ} {F : ∀ p : ℕ,Finset (ZMod p)}

lemma next_avoid (hp : p.Prime) (hp' : 2 < p) {E : Finset (ZMod p)}
    (hx : ¬p ∣ x) (hd : d ≤ 2*x+1)
    (h₁ : ((2*x+1+d:ℕ):ZMod p)∉E) (h₂ : ((2*x+1-d:ℕ):ZMod p)∉E) :
    (x:ZMod p)∉nextClasses E d := by
  let : Fact (p.Prime) := ⟨hp⟩
  have ht := odd_modulus hp hp'
  intro he
  rcases mem_insert.mp he with he|he
  · exact hx ((ZMod.natCast_eq_zero_iff _ _).mp he)
  rcases mem_union.mp he with he|he
  · obtain ⟨a,ha,h⟩ := mem_image.mp he
    rw [←div_eq_mul_inv,div_eq_iff ht] at h
    apply h₁
    push_cast
    rw [show 2*(x:ZMod p)+1+d=a by linear_combination -h]
    exact ha
  obtain ⟨a,ha,h⟩ := mem_image.mp he
  rw [←div_eq_mul_inv,div_eq_iff ht] at h
  apply h₂
  rw [Nat.cast_sub hd]
  push_cast
  rw [show 2*(x:ZMod p)+1-d=a by linear_combination -h]
  exact ha

def collision (F : ∀ p : ℕ,Finset (ZMod p)) := fun p => clash (F p)
def keep (P : Finset ℕ) (F : ∀ p : ℕ,Finset (ZMod p)) (d : ℕ) :=
  P.filter fun p => (d:ZMod p)∉F p

def mask (P : Finset ℕ) (F : ∀ p : ℕ,Finset (ZMod p)) (m : ℕ) :=
  ∀ p∈P,(F p).card = m

def avoids (P : Finset ℕ) (F : ∀ p : ℕ,Finset (ZMod p)) (B : Finset ℕ) :=
  ∀ x∈B,∀ p∈P,(x:ZMod p)∉F p

theorem lift_next (hp : ∀ p∈P,p.Prime) (ht : ∀ p∈P,2 < p)
    (hf : mask P F m) {B : Finset ℕ} (hv : avoids P F B)
    (hx : ∀ x∈S,∀ p∈P, ¬p∣x)
    (hs : ∀ x∈S,d ≤ 2*x+1 ∧ 2*x+1+d∈B ∧ 2*x+1-d∈B) :
    mask (keep P (collision F) d) (fun p => nextClasses (F p) d) (2*m+1) ∧
    avoids (keep P (collision F) d) (fun p => nextClasses (F p) d) S := by
  constructor
  · intro p h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact (next_size (hp _ h₁) (ht _ h₁) (E:=F p) h₂).trans (by rw [hf _ h₁])
  intro x h p h'
  have hh := (mem_filter.mp h').1
  obtain ⟨h₀,h₁,h₂⟩ := hs _ h
  exact next_avoid (hp _ hh) (ht _ hh) (hx _ h _ hh) h₀ (hv _ h₁ _ hh) (hv _ h₂ _ hh)
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {P S : Finset ℕ} {N J r T D m p d x : ℕ} {F : ∀ p : ℕ,Finset (ZMod p)}

lemma preserve_gain (hp : ∀ p∈P,p.Prime) (hm : ∀ p∈P,2*m ≤ p)
    (hd : lack P F 1 d ≤ 2) :
    sieveGain P m ≤ sieveGain (keep P F d) m * exp (4*m) := by
  have hh (p : ℕ) (h : p∈P) : 1+ratio m p ≤
      (if (d:ZMod p)∉F p then 1+ratio m p else 1) * exp (2*m*loss F 1 p d) := by
    have hn := (hp p h).not_dvd_one
    by_cases he : (d:ZMod p)∈F p
    · simp only [he,not_true_eq_false,ite_false,loss,hn,not_false_eq_true,and_self,
        ite_true,one_mul]
      rw [←mul_div_assoc,mul_one]
      exact ratio_bound (hm p h) le_rfl (hp p h).pos
    simp [he,loss]
  have hu : 0 ≤ sieveGain (keep P F d) m :=
    zero_le_one.trans (normalized fun p h => hm p (mem_filter.mp h).1)
  have he := prod_le_prod₀ (fun p h => add_nonneg zero_le_one (ratio_nn (hm p h))) hh
  rw [prod_mul_distrib,←Real.exp_sum,←mul_sum,←prod_filter] at he
  exact he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    change 2*(m:ℝ)*lack P F 1 d ≤ 4*m
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg m)])) hu)

theorem clash_rare {Z : ℕ} (hp : ∀ p∈P,p.Prime) (ht : ∀ p∈P,T < p) (ht' : 0 < T)
    (hz : ∀ p∈P,p ≤ Z) (hf : mask P F m) (N : ℕ) :
    ((steep P (collision F) N).card:ℝ) ≤
      N*((((m*m+2*m:ℕ):ℝ))/T)^T + (((m*m+2*m:ℕ):ℝ)*(1+log Z))^T := by
  apply rare_explicit hp ht ht' hz
  intro p h
  exact (clash_size (F p)).trans (by rw [hf _ h])

lemma cost_of_clear (h : d∉steep P F N) (hd : d < N) : lack P F 1 d ≤ 2 :=
  (lt_of_not_ge fun he => h (mem_filter.mpr ⟨mem_range.mpr hd,he⟩)).le

lemma shape_of_mask {B : Finset ℕ} (hf : mask P F m) (ha : avoids P F B) : Shape B P m :=
  fun p hp => ⟨F p,hf p hp,fun _ hx => ha _ hx p hp⟩
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {P S : Finset ℕ} {N J r T D m p d x : ℕ} {F : ∀ p : ℕ,Finset (ZMod p)}

def branchClash (E : Finset (ZMod p)) :=
  insert 0 ((E.image fun a : ZMod p => 2*a) ∪ (E.image fun a : ZMod p => -(2*a)))

def branchClasses (E : Finset (ZMod p)) (v : ℕ) :=
  insert ((v:ZMod p)*(2:ZMod p)⁻¹) (insert (-(v:ZMod p)*(2:ZMod p)⁻¹) E)

lemma branch_size (hp : p.Prime) (hp' : 2 < p) {E : Finset (ZMod p)}
    (hd : (d:ZMod p)∉branchClash E) : (branchClasses E d).card = E.card+2 := by
  let : Fact (p.Prime) := ⟨hp⟩
  have ht := odd_modulus hp hp'
  have h₀ : (d:ZMod p) ≠ 0 := fun h => hd (mem_insert.mpr (.inl h))
  have hn : -(d:ZMod p)*(2:ZMod p)⁻¹ ∉ E := by
    intro h
    apply hd
    refine mem_insert.mpr (.inr (mem_union.mpr (.inr (mem_image.mpr ⟨_,h,?_⟩))))
    field_simp
  have h₁ : (d:ZMod p)*(2:ZMod p)⁻¹ ∉ insert (-(d:ZMod p)*(2:ZMod p)⁻¹) E := by
    intro h
    rcases mem_insert.mp h with h|h
    · have he : (d:ZMod p) = -d := mul_right_cancel₀ (inv_ne_zero ht) h
      exact mul_ne_zero ht h₀ (by linear_combination he)
    apply hd
    refine mem_insert.mpr (.inr (mem_union.mpr (.inl (mem_image.mpr ⟨_,h,?_⟩))))
    field_simp
  rw [branchClasses,card_insert_of_notMem h₁,card_insert_of_notMem hn]

lemma branch_avoid (hp : p.Prime) (hp' : 2 < p) {E : Finset (ZMod p)}
    (hx : (x:ZMod p)∉E) (hd : d ≤ 2*x)
    (h₁ : ¬p ∣ 2*x+d) (h₂ : ¬p ∣ 2*x-d) :
    (x:ZMod p)∉branchClasses E d := by
  let : Fact (p.Prime) := ⟨hp⟩
  have ht := odd_modulus hp hp'
  rw [←ZMod.natCast_eq_zero_iff] at h₁ h₂
  rw [Nat.cast_sub hd] at h₂
  push_cast at h₁ h₂
  intro he
  rcases mem_insert.mp he with he|he
  · rw [←div_eq_mul_inv,eq_div_iff ht] at he
    exact h₂ (by linear_combination he)
  rcases mem_insert.mp he with he|he
  · rw [←div_eq_mul_inv,eq_div_iff ht] at he
    exact h₁ (by linear_combination he)
  exact hx he

def branchLoss (F : ∀ p : ℕ,Finset (ZMod p)) := fun p => branchClash (F p)

theorem branch_rare {Z : ℕ} (hp : ∀ p∈P,p.Prime)
    (ht : ∀ p∈P,T < p) (ht' : 0 < T) (hz : ∀ p∈P,p ≤ Z)
    (hf : mask P F m) (N : ℕ) :
    ((steep P (branchLoss F) N).card:ℝ) ≤
      N*(((2*m+1:ℕ):ℝ)/T)^T + (((2*m+1:ℕ):ℝ)*(1+log Z))^T := by
  apply rare_explicit hp ht ht' hz
  intro p h
  unfold branchLoss branchClash
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  rw [two_mul,←hf p h]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {P S : Finset ℕ} {N J r T D m p d x : ℕ} {F : ∀ p : ℕ,Finset (ZMod p)}

theorem lift_branch (hp : ∀ p∈P,p.Prime) (ht : ∀ p∈P,2 < p)
    (hf : mask P F m) (hv : avoids P F S)
    (hs : ∀ x∈S,d ≤ 2*x ∧ ∀ p∈P, ¬p∣2*x+d ∧ ¬p∣2*x-d) :
    mask (keep P (branchLoss F) d) (fun p => branchClasses (F p) d) (m+2) ∧
    avoids (keep P (branchLoss F) d) (fun p => branchClasses (F p) d) S := by
  constructor
  · intro p h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact (branch_size (hp _ h₁) (ht _ h₁) (E:=F p) h₂).trans (by rw [hf _ h₁])
  intro x h p h'
  have hh := (mem_filter.mp h').1
  have hu := (hs x h).2 p hh
  exact branch_avoid (hp _ hh) (ht _ hh) (hv _ h _ hh) (hs x h).1 hu.1 hu.2

lemma bound_drop (hp : ∀ p∈P,p.Prime) (hm : ∀ p∈P,2*m ≤ p)
    (hd : d∉steep P F N) (hd' : d < N) :
    sieveGain P m ≤ sieveGain (keep P F d) m * exp (4*m) :=
  preserve_gain hp hm (cost_of_clear hd hd')

lemma keep_subset (P : Finset ℕ) (F : ∀ p : ℕ,Finset (ZMod p)) (d : ℕ) :
    keep P F d ⊆ P := filter_subset _ _
end
end Barycenter.TowerMoment
#print axioms Barycenter.TowerMoment.next_size
#print axioms Barycenter.TowerMoment.next_avoid
#print axioms Barycenter.TowerMoment.clash_rare
#print axioms Barycenter.TowerMoment.lift_next
#print axioms Barycenter.TowerMoment.branch_size
#print axioms Barycenter.TowerMoment.branch_avoid
#print axioms Barycenter.TowerMoment.branch_rare
#print axioms Barycenter.TowerMoment.lift_branch
#print axioms Barycenter.TowerMoment.bound_drop
