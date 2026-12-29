-- Select disjoint exact first steps across roots, moduli, sides, partners and branches.
-- Partial result for L-goldbach-gn11-central-barycenter. See DISJOINT-REPLIES.md.
-- Extends MovingWindows, with exclusions for both prime values and distances.
import MovingWindows

-- replyCost
namespace Barycenter.Replies
open Barycenter.PartnerCore
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow Barycenter.IntervalLaunch
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info rectangle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J X F G : Finset ℕ}


def quartet (p s e x : ℕ) : Finset ℕ :=
  let m := 2*(p+s+e)
  let q := plus p e x
  let z := minus p e x
  [q,z,m-q,m-z].toFinset

def avoid (p s e : ℕ) (F G : Finset ℕ) :=
  (F.image (Nat.dist (2*p+e)) ∪ F.image (Nat.dist (2*s+e))) ∪ G

lemma avoid_bound (p s e : ℕ) (F G : Finset ℕ) :
    (avoid p s e F G).card ≤ 2*F.card+G.card := by
  let U := F.image (Nat.dist (2*p+e))
  let V := F.image (Nat.dist (2*s+e))
  have h₁ : U.card ≤ F.card := card_image_le
  have h₂ : V.card ≤ F.card := card_image_le
  have h₃ := card_union_le U V
  have h₄ := card_union_le (U ∪ V) G
  change ((U ∪ V) ∪ G).card ≤ _
  omega

lemma quartet_size (hx : parallel_gaps d p s e x) : (quartet p s e x).card = 4 := by
  exact List.toFinset_card_of_nodup hx.1

lemma avoid_safe (h : first_step t (p+s) p e x) (hx : x∉avoid p s e F G) :
    Disjoint (quartet p s e x) F ∧ x∉G := by
  rw [avoid,mem_union,not_or] at hx
  refine ⟨Finset.disjoint_left.mpr ?_,hx.2⟩
  intro q hq hF
  have ha := h.1.1
  have hb := (parent_mem.mp h.1.2.2.2.2.1).1.1
  simp only [quartet,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false,
      plus, minus] at hq
  unfold plus at hb
  apply hx.1
  rcases hq with hq|hq|hq|hq
  · exact mem_union_left _ (mem_image.mpr ⟨q,hF,by unfold Nat.dist;omega⟩)
  · exact mem_union_left _ (mem_image.mpr ⟨q,hF,by unfold Nat.dist;omega⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨q,hF,by unfold Nat.dist;omega⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨q,hF,by unfold Nat.dist;omega⟩)

def reply (t p s d e x : ℕ) :=
  first_step (8*t) (p+s) p e x ∧ first_step (8*t) (p+s) s e x ∧
  parallel_gaps d p s e x

lemma find (hr : nearby b v B C D t p s d) (he : e ≤ 1)
    (hc : 2097152*(log t)^8*(2*(F.card:ℝ)+G.card) < t) :
    ∃ x : ℕ, reply t p s d e x ∧ Disjoint (quartet p s e x) F ∧ x∉G := by
  obtain ⟨X,hX,hx⟩ := hr.2.2.2.2.2.2.2.2 e he
  have hu : ¬X ⊆ avoid p s e F G := by
    intro hu
    have hz : (X.card:ℝ) ≤ 2*(F.card:ℝ)+G.card := by
      exact_mod_cast (card_le_card hu).trans (avoid_bound p s e F G)
    exact (not_le.mpr hc) (hX.trans (mul_le_mul_of_nonneg_left hz (by positivity)))
  obtain ⟨x,hm,hn⟩ := not_subset.mp hu
  exact ⟨x,hx x hm,avoid_safe (hx x hm).1 hn⟩

#print axioms avoid_bound
#print axioms quartet_size
#print axioms avoid_safe
#print axioms find
end
end Barycenter.Replies

-- replyInduct
namespace Barycenter.Replies
open Barycenter.PartnerCore
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow Barycenter.IntervalLaunch
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info rectangle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J X F G : Finset ℕ}

variable {ι : Type} {I : Finset ι} {f g l z : ι → ℕ}

def scheduled (t : ℕ) (I : Finset ι) (f g l z : ι → ℕ) (F G : Finset ℕ) (x : ι → ℕ) :=
  ∀ i∈I, reply t (f i) (g i) (l i) (z i) (x i) ∧
    Disjoint (quartet (f i) (g i) (z i) (x i)) F ∧ x i∉G ∧
    ∀ j∈I, i≠j → Disjoint (quartet (f i) (g i) (z i) (x i))
      (quartet (f j) (g j) (z j) (x j)) ∧ x i≠x j

lemma extend {i : ι} {x : ι → ℕ} {w : ℕ} (hi : i∉I)
    (hw : reply t (f i) (g i) (l i) (z i) w)
    (hF : Disjoint (quartet (f i) (g i) (z i) w) F) (hG : w∉G)
    (hx : scheduled t I f g l z (F ∪ quartet (f i) (g i) (z i) w) (insert w G) x) :
    scheduled t (insert i I) f g l z F G (fun j => if j=i then w else x j) := by
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · simp only [ite_true]
    refine ⟨hw,hF,hG,?_⟩
    intro k hk hjk
    have hki := Ne.symm hjk
    simp only [hki,ite_false]
    obtain ⟨_,hd,hne,_⟩ := hx k ((mem_insert.mp hk).resolve_left hki)
    exact ⟨(Finset.disjoint_union_right.mp hd).2.symm,
      Ne.symm (fun he => hne (mem_insert.mpr (.inl he)))⟩
  have hji : j≠i := fun h => hi (h ▸ hj)
  simp only [hji,ite_false]
  obtain ⟨hr,hd,hne,hp⟩ := hx j hj
  refine ⟨hr,(Finset.disjoint_union_right.mp hd).1,
    fun he => hne (mem_insert_of_mem he),?_⟩
  intro k hk hjk
  rcases mem_insert.mp hk with rfl|hk
  · simp only [ite_true]
    exact ⟨(Finset.disjoint_union_right.mp hd).2,
      fun he => hne (mem_insert.mpr (.inl he))⟩
  have hki : k≠i := fun h => hi (h ▸ hk)
  simp only [hki,ite_false]
  exact hp k hk hjk

theorem schedule (hl : 0 < log t)
    (hr : ∀ i∈I, nearby b v B C D t (f i) (g i) (l i) ∧ z i ≤ 1)
    (hc : 2097152*(log t)^8*(2*(F.card:ℝ)+G.card+9*I.card) ≤ t) :
    ∃ x, scheduled t I f g l z F G x := by
  induction I using Finset.induction_on generalizing F G with
  | empty => exact ⟨fun _ => 0,fun i hi => by simp at hi⟩
  | @insert i I hi ih =>
    obtain ⟨h₁,h₂⟩ := hr i (mem_insert_self i I)
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one] at hc
    have hz : 2097152*(log t)^8*(2*(F.card:ℝ)+G.card) < t := by
      apply lt_of_lt_of_le _ hc
      apply mul_lt_mul_of_pos_left _ (by positivity)
      linarith only [Nat.cast_nonneg (α:=ℝ) I.card]
    obtain ⟨w,hw,hF,hG⟩ := find h₁ h₂ hz
    let R := quartet (f i) (g i) (z i) w
    have hR : ((F ∪ R).card:ℝ) ≤ F.card+4 := by
      exact_mod_cast (card_union_le F R).trans (by rw [show R.card=4 from quartet_size hw.2.2])
    have hS : ((insert w G).card:ℝ) ≤ G.card+1 := by
      exact_mod_cast card_insert_le w G
    have hm : 2097152*(log t)^8*
        (2*((F ∪ R).card:ℝ)+(insert w G).card+9*I.card) ≤ t := by
      apply le_trans _ hc
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hR,hS]
    obtain ⟨x,hx⟩ := ih (fun j hj => hr j (mem_insert_of_mem hj)) hm
    exact ⟨_,extend hi hw hF hG hx⟩

#print axioms extend
#print axioms schedule
end
end Barycenter.Replies

-- replyBudget
namespace Barycenter.Replies
open Barycenter.PartnerCore
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow Barycenter.IntervalLaunch
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info rectangle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J X F G : Finset ℕ}


abbrev Place := ℕ × ℕ × Bool
abbrev Ticket := Place × ℕ × ℕ

def places (b t : ℕ) (P : Finset ℕ) : Finset Place :=
  P ×ˢ (Icc 1 ⌊(log t)^b⌋₊ ×ˢ univ)

def tickets (b t : ℕ) (P : Finset ℕ) (S : Place → Finset ℕ) : Finset Ticket :=
  (places b t P).biUnion fun z => {z} ×ˢ (S z ×ˢ range 2)

def reserve (a b t : ℕ) : ℕ := ⌊(t:ℝ)/(134217728*(log t)^(a+3*b+16))⌋₊

lemma ticket_mem {z : Ticket} {S : Place → Finset ℕ} :
    z∈tickets b t P S ↔ z.1∈places b t P ∧ z.2.1∈S z.1 ∧ z.2.2 ≤ 1 := by
  simp only [tickets,mem_biUnion,mem_product,mem_singleton,mem_range]
  constructor
  · rintro ⟨y,hy,h,h₁,h₂⟩
    subst y
    exact ⟨hy,h₁,by omega⟩
  rintro ⟨h,h₁,h₂⟩
  exact ⟨z.1,h,rfl,h₁,by omega⟩

lemma ticket_count {S : Place → Finset ℕ}
    (hS : ∀ z∈places b t P, (S z).card = k) :
    (tickets b t P S).card ≤ P.card * ⌊(log t)^b⌋₊ * k * 4 := by
  refine le_trans (card_biUnion_le (s:=places b t P) (t:=fun z => {z} ×ˢ (S z ×ˢ range 2))) ?_
  have h : ∀ z∈places b t P,
      ({z} ×ˢ (S z ×ˢ range 2)).card = k*2 := by
    intro z hz
    simp only [card_product,card_singleton,hS z hz,card_range,one_mul]
  rw [sum_congr rfl h,sum_const,smul_eq_mul]
  simp only [places,card_product,card_univ,Fintype.card_bool,Nat.card_Icc,
    Nat.add_sub_cancel]
  exact le_of_eq (by ring)

lemma ticket_budget {S : Place → Finset ℕ} (hl : 1 ≤ log t)
    (hS : ∀ z∈places b t P, (S z).card = reserve a b t)
    (hp : (P.card:ℝ) ≤ (log t)^(a+2*b+8))
    (hc : 8388608*(log t)^8*(2*(F.card:ℝ)+G.card) ≤ t) :
    2097152*(log t)^8*(2*(F.card:ℝ)+G.card+9*(tickets b t P S).card) ≤ t := by
  have hl' : 0 < log t := by linarith only [hl]
  have h : ((tickets b t P S).card:ℝ) ≤
      P.card * (⌊(log t)^b⌋₊:ℝ) * reserve a b t * 4 := by
    exact_mod_cast ticket_count hS
  have h' : ((tickets b t P S).card:ℝ) ≤
      (log t)^(a+2*b+8)*(log t)^b*reserve a b t*4 := by
    apply h.trans
    gcongr
    exact Nat.floor_le (by positivity)
  have hk : (reserve a b t:ℝ) * (134217728*(log t)^(a+3*b+16)) ≤ t := by
    apply (le_div_iff₀ (by positivity)).mp
    exact Nat.floor_le (by positivity)
  have hd : 33554432*(log t)^8*((tickets b t P S).card:ℝ) ≤ t := by
    apply le_trans (mul_le_mul_of_nonneg_left h' (by positivity))
    refine le_trans (le_of_eq ?_) hk
    rw [show a+3*b+16=a+2*b+8+b+8 by omega,pow_add _ (a+2*b+8+b),
      pow_add _ (a+2*b+8)]
    ring
  linarith only [hd,hc,Nat.cast_nonneg (α:=ℝ) t]

#print axioms ticket_mem
#print axioms ticket_count
#print axioms ticket_budget
end
end Barycenter.Replies

-- replyAll
namespace Barycenter.Replies
open Barycenter.PartnerCore
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow Barycenter.IntervalLaunch
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info rectangle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J X F G : Finset ℕ}


def side_pool (a b v B C D t : ℕ) (z : Place) (S : Finset ℕ) :=
  S ⊆ slice t ∧ S.card = reserve a b t ∧ ∀ s∈S,
    (if z.2.2 then z.1 < s else s < z.1) ∧ nearby (b+1) v B C D t z.1 s z.2.1

lemma choose_side (hl : 1 ≤ log t)
    (hq : bilateral (a+2) (b+1) v B C D t (slice t) Q) (hp : P ⊆ Q)
    {z : Place} (hz : z∈places b t P) :
    ∃ S : Finset ℕ, side_pool a b v B C D t z S := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hz
  obtain ⟨h₃,h₄⟩ := mem_Icc.mp (mem_product.mp h₂).1
  have h₅ : (z.2.1:ℝ) ≤ (log t)^(b+1) :=
    (Nat.le_floor_iff (by positivity : 0 ≤ (log t)^b)).mp h₄ |>.trans
      (pow_le_pow_right₀ hl (Nat.le_succ b))
  obtain ⟨S,hS,hs,hm⟩ := hq z.1 (hp h₁) z.2.1 h₃ h₅ z.2.2
  have he : a+2+3*(b+1)+11 = a+3*b+16 := by omega
  rw [he,mul_comm _ (S.card:ℝ)] at hs
  have h : reserve a b t ≤ S.card := by
    have hl' : 0 < log t := by linarith only [hl]
    exact Nat.floor_le_of_le ((div_le_iff₀ (by positivity)).mpr hs)
  obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq h
  exact ⟨Y,hY.trans hS,hy,fun s h => hm s (hY h)⟩

lemma reserve_grows (a b : ℕ) :
    ∀ᶠ t : ℕ in atTop, (t:ℝ) ≤ 268435456*(log t)^(a+3*b+16)*reserve a b t := by
  filter_upwards [Twin.slow (a+3*b+16+1),log_event 268435456] with t hs hl
  have hl' : 0 < log t := by linarith only [hl]
  rw [pow_succ] at hs
  have hk := mul_le_mul_of_nonneg_left hl (show 0 ≤ (log t)^(a+3*b+16) by positivity)
  have h : (t:ℝ) < ((reserve a b t:ℝ)+1)*(134217728*(log t)^(a+3*b+16)) := by
    apply (div_lt_iff₀ (by positivity)).mp
    exact Nat.lt_floor_add_one _
  linarith only [hs,hk,h]

def dispatch (a b v B C D t : ℕ) (P F G : Finset ℕ) :=
  ∃ (S : Place → Finset ℕ) (x : Ticket → ℕ),
    (∀ z∈places b t P, side_pool a b v B C D t z (S z)) ∧
    scheduled t (tickets b t P S) (fun z => z.1.1) (fun z => z.2.1)
      (fun z => z.1.2.1) (fun z => z.2.2) F G x

theorem simultaneous_dispatch (a b v B C D : ℕ) :
    ∀ᶠ t : ℕ in atTop, (t:ℝ) ≤ 268435456*(log t)^(a+3*b+16)*reserve a b t ∧
      ∃ Q ⊆ slice t, ((slice t \ Q).card:ℝ)*(log t)^a ≤ (slice t).card ∧
        ∀ P ⊆ Q, (P.card:ℝ) ≤ (log t)^(a+2*b+8) →
          ∀ F G : Finset ℕ, 8388608*(log t)^8*(2*(F.card:ℝ)+G.card) ≤ t →
            dispatch a b v B C D t P F G := by
  filter_upwards [all_primes a b v B C D,log_event 1,reserve_grows a b] with t ht hl hk
  obtain ⟨Q,hQ,hq,hb,_⟩ := ht
  refine ⟨hk,Q,hQ,hq,?_⟩
  intro P hp hP F G hc
  have hs : ∀ z∈places b t P, ∃ S : Finset ℕ, side_pool a b v B C D t z S :=
    fun _ hz => choose_side hl hb hp hz
  choose! S hS using hs
  have hu := ticket_budget hl (fun z hz => (hS z hz).2.1) hP hc
  have hr : ∀ z∈tickets b t P S,
      nearby (b+1) v B C D t z.1.1 z.2.1 z.1.2.1 ∧ z.2.2 ≤ 1 := by
    intro z hz
    obtain ⟨h₁,h₂,h₃⟩ := ticket_mem.mp hz
    exact ⟨((hS z.1 h₁).2.2 z.2.1 h₂).2,h₃⟩
  obtain ⟨x,hx⟩ := schedule (f:=fun z : Ticket => z.1.1)
    (g:=fun z => z.2.1) (l:=fun z => z.1.2.1) (z:=fun z => z.2.2)
    (by linarith only [hl]) hr hu
  exact ⟨S,x,hS,hx⟩

#print axioms choose_side
#print axioms reserve_grows
#print axioms simultaneous_dispatch
end
end Barycenter.Replies

-- replyConsequences
namespace Barycenter.Replies
open Barycenter.PartnerCore
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow Barycenter.IntervalLaunch
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info rectangle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J X F G : Finset ℕ}

variable {ι : Type} {I : Finset ι} {f g l z w : ι → ℕ}

lemma scheduled_card (hs : scheduled t I f g l z F G w) :
    (I.biUnion fun i => quartet (f i) (g i) (z i) (w i)).card = 4*I.card ∧
      (I.image w).card = I.card := by
  constructor
  · rw [card_biUnion (fun i hi j hj h => ((hs i hi).2.2.2 j hj h).1)]
    rw [sum_congr rfl (g:=fun _ => 4)
      (fun i hi => quartet_size (hs i hi).1.2.2),sum_const,smul_eq_mul,mul_comm]
  apply card_image_of_injOn
  intro i hi j hj h
  exact Classical.byContradiction fun hn => ((hs i hi).2.2.2 j hj hn).2 h

lemma quartet_prime (hr : reply t p s d e x) (hq : q∈quartet p s e x) :
    q.Prime ∧ q∈labels (8*t) (p+s+e) := by
  obtain ⟨h,h₁,h₂,h₃,h₄⟩ := hr.1
  have hu := (parent_mem.mp h.2.2.2.2.1).1
  have hv := (parent_mem.mp h.2.2.2.2.2).1
  simp only [quartet,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact ⟨hu.2.1,h₁⟩
  · exact ⟨hv.2.1,h₂⟩
  · exact ⟨hu.2.2,h₃⟩
  · exact ⟨hv.2.2,h₄⟩

lemma all_intervals {S : Place → Finset ℕ} (hl : 2 ≤ log t)
    (hS : ∀ y∈places b t P, side_pool a b v B C D t y (S y))
    (hp : p∈P) (hd : 1 ≤ d) (hD : (d:ℝ) ≤ (log t)^b)
    (hu : u ≤ p) (hu' : p ≤ u+h) (hh : (t:ℝ) ≤ h*(log t)^b) :
    ∃ dir : Bool, let y := (p,d,dir);
      y∈places b t P ∧ S y ⊆ slice t ∩ Icc u (u+h) ∧ (S y).card = reserve a b t ∧
      ∀ s∈S y, ∀ e≤1, (y,s,e)∈tickets b t P S := by
  let dir := decide (2*p ≤ 2*u+h)
  let y : Place := (p,d,dir)
  have hy : y∈places b t P :=
    mem_product.mpr ⟨hp,mem_product.mpr
      ⟨mem_Icc.mpr ⟨hd,Nat.le_floor hD⟩,mem_univ _⟩⟩
  obtain ⟨h₁,h₂,h₃⟩ := hS y hy
  refine ⟨dir,hy,?_,h₂,fun _ hs _ he => ticket_mem.mpr ⟨hy,hs,he⟩⟩
  intro s hs
  obtain ⟨he,hN⟩ := h₃ s hs
  have ht := inside_half hl hh hN.2.1
  change 2 * Nat.dist p s < h at ht
  unfold Nat.dist at ht
  refine mem_inter.mpr ⟨h₁ hs,mem_Icc.mpr ?_⟩
  simp only [y,dir,decide_eq_true_eq] at he
  split at he <;> omega

#print axioms scheduled_card
#print axioms quartet_prime
#print axioms all_intervals
end
end Barycenter.Replies
