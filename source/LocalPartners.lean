-- Neighbouring exact prime partners for every small modulus on one surviving set.
-- Partial result for L-goldbach-gn11-central-barycenter. See LOCAL-PARTNERS.md.
-- Extends PartnerCore to simultaneous families and translates between prime pairs.
import PartnerCore

-- multiPrune
namespace Barycenter.PartnerCore
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow Barycenter.IntervalLaunch
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info rectangle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}

variable {ι : Type} {I : Finset ι} {A : ι → Finset ℕ}

def compatible (t : ℕ) (T K : ℝ) (I : Finset ι) (A : ι → Finset ℕ) (Q : Finset ℕ) :=
  ∀ z∈I, ∀ p∈Q ∩ A z, T ≤ K*degree t (Q ∩ A z) p

theorem simultaneous_prune (P : Finset ℕ) (t : ℕ) {T K : ℝ}
    (hk : 0 ≤ K) (I : Finset ι) (A : ι → Finset ℕ) :
    ∃ Q ⊆ P, compatible t T K I A Q ∧
      ∃ E : ι → Finset ℕ, P \ Q ⊆ I.biUnion E ∧
        ∀ z∈I, E z ⊆ P ∩ A z ∧ K*edges t (E z) ≤ 2*T*((E z).card:ℝ) := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hh : compatible t T K I A P
    · exact ⟨P,Subset.refl _,hh,fun _ => ∅,by simp,fun _ _ => by simp [edges]⟩
    unfold compatible at hh
    push Not at hh
    obtain ⟨z,hz,p,hp,h⟩ := hh
    obtain ⟨hp₀,hp₁⟩ := mem_inter.mp hp
    obtain ⟨Q,hQ,hq,E,hE,he⟩ := ih (P.erase p) (erase_ssubset hp₀)
    let F (w : ι) := if w=z then insert p (E z) else E w
    have hf (w : ι) : E w ⊆ F w := by
      by_cases hw : w=z
      · subst w;simpa only [F,ite_eq_left rfl] using subset_insert p (E z)
      simp [F,hw]
    refine ⟨Q,hQ.trans (erase_subset _ _),hq,F,?_,?_⟩
    · intro q hu
      obtain ⟨hu,hv⟩ := mem_sdiff.mp hu
      by_cases hqp : q=p
      · subst q
        exact mem_biUnion.mpr ⟨z,hz,by simp [F]⟩
      obtain ⟨w,hw,hj⟩ := mem_biUnion.mp (hE (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hqp,hu⟩,hv⟩))
      exact mem_biUnion.mpr ⟨w,hw,hf w hj⟩
    intro w hw
    obtain ⟨h₁,h₂⟩ := he w hw
    have hs : E w ⊆ P ∩ A w := h₁.trans (inter_subset_inter (erase_subset _ _) (Subset.refl _))
    by_cases hn : w=z
    · subst w
      have hne : p∉E z := fun hh => notMem_erase _ _ (mem_inter.mp (h₁ hh)).1
      have hi := insert_subset hp hs
      have hp' := (mul_le_mul_of_nonneg_left (degree_mono t p hi) hk).trans h.le
      have hg := mul_le_mul_of_nonneg_left (edge_add hne t) hk
      rw [show F z=insert p (E z) by simp [F]]
      refine ⟨hi,?_⟩
      rw [card_insert_of_notMem hne,Nat.cast_add,Nat.cast_one]
      linarith only [hg,hp',h₂]
    simpa only [F,ite_eq_right hn] using (And.intro hs h₂)

#print axioms simultaneous_prune
end
end Barycenter.PartnerCore

-- multiBound
namespace Barycenter.PartnerCore
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow Barycenter.IntervalLaunch
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info rectangle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}

variable {ι : Type} {I : Finset ι} {A : ι → Finset ℕ}

lemma covered_bound (hl : 0 < log t) (hi : (I.card:ℝ) ≤ (log t)^b)
    (he : ∀ z∈I, ((A z).card:ℝ)*(log t)^(a+b+1) ≤ t)
    (hp : P ⊆ I.biUnion A) : (P.card:ℝ)*(log t)^(a+1) ≤ t := by
  have hs : (P.card:ℝ) ≤ ∑ z∈I, ((A z).card:ℝ) := by
    exact_mod_cast (card_le_card hp).trans (card_biUnion_le (s:=I) (t:=A))
  have h := sum_le_sum (s:=I) he
  rw [←sum_mul,sum_const,nsmul_eq_mul] at h
  have hq := (mul_le_mul_of_nonneg_right hs (pow_nonneg hl.le (a+b+1))).trans
    (h.trans (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)))
  rw [show a+b+1=a+1+b by omega,pow_add,←mul_assoc,mul_comm _ (t:ℝ)] at hq
  exact le_of_mul_le_mul_right hq (by positivity)

lemma fits_network (ht : 8192 ≤ t) (hl : 1000000000000 ≤ log t)
    (hu : ∀ p, ((hidden (trouble 9 v B C D (8*t)) p).card:ℝ)*(log t)^(a+9+1) ≤ 17*t)
    (hf : ∀ i∈block (8*t), i∉trouble 9 v B C D (8*t) → fit 9 v B C D (8*t) i)
    (hs : Q ⊆ slice t)
    (hq : ∀ p∈Q, (t:ℝ) ≤ 67108864*(log t)^(a+9)*degree t Q p) :
    network a v B C D t Q := by
  let U := trouble 9 v B C D (8*t)
  refine fun p he =>
    ⟨(Q.filter (related t p)) \ hidden U p,sdiff_subset.trans (filter_subset _ _),
      enough_partners hl (hq p he) (hu p),?_⟩
  intro s hs'
  obtain ⟨hg,hn⟩ := mem_sdiff.mp hs'
  obtain ⟨hx,hr⟩ := mem_filter.mp hg
  exact connect ht hl (hs he) (hs hx) hr hf hn

theorem simultaneous (a b v B C D : ℕ) (ι : Type) :
    ∀ᶠ t : ℕ in atTop, ∀ P ⊆ slice t, ∀ I : Finset ι,
      (I.card:ℝ) ≤ (log t)^b → ∀ A : ι → Finset ℕ,
      ∃ Q ⊆ P, ((P \ Q).card:ℝ)*(log t)^a ≤ t ∧
        ∀ z∈I, network (a+b) v B C D t (Q ∩ A z) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (fit_event 9 v B C D (by decide))
  filter_upwards [RowSpectrum.rare_loss (a+1),hidden_budget (a+b) v B C D,
    eventually_ge_atTop (N+8192),log_event 1000000000000] with t hs hU ht hl P hp I hi A
  have hl' : 0 < log t := by linarith only [hl]
  let U := P ∩ rich t
  obtain ⟨Q,hQ,hq,E,hE,he⟩ := simultaneous_prune U t (T:=(t:ℝ))
    (show 0 ≤ 67108864*(log t)^(a+b+9) by positivity) I A
  have he' (z) (hz : z∈I) : ((E z).card:ℝ)*(log t)^(a+b+1) ≤ t := by
    obtain ⟨h₁,h₂⟩ := he z hz
    exact pruned_bound (by omega) hl' (h₁.trans (inter_subset_left.trans inter_subset_right)) h₂
  have hm := covered_bound hl' hi he' hE
  have hu : (P \ rich t).card ≤ (scarce (48*t)).card :=
    (card_le_card (sdiff_subset_sdiff hp (Subset.refl _))).trans (RowSpectrum.lost_card (by omega))
  have hx : P \ Q ⊆ (P \ rich t) ∪ (U \ Q) := by
    intro p h
    obtain ⟨hp₁,hp₂⟩ := mem_sdiff.mp h
    by_cases hm' : p∈rich t
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hp₁,hm'⟩,hp₂⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hp₁,hm'⟩)
  have hw : ((P \ Q).card:ℝ) ≤ ((scarce (48*t)).card:ℝ) + ((U \ Q).card:ℝ) := by
    exact_mod_cast (card_le_card hx).trans ((card_union_le _ _).trans (Nat.add_le_add_right hu _))
  have hsub : Q ⊆ P := hQ.trans inter_subset_left
  refine ⟨Q,hsub,?_,fun z hz => fits_network (by omega) hl hU (hN _ (by omega))
      (inter_subset_left.trans (hsub.trans hp)) (hq z hz)⟩
  have h₁ := mul_le_mul_of_nonneg_right hw (pow_nonneg hl'.le (a+1))
  have h₂ := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ ((P \ Q).card:ℝ)*(log t)^a by positivity)
  rw [pow_succ] at h₁ hs hm
  linarith only [hs,hm,h₁,h₂,Nat.cast_nonneg (α:=ℝ) t]

#print axioms covered_bound
#print axioms simultaneous
end
end Barycenter.PartnerCore

-- multiGrid
namespace Barycenter.PartnerCore
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow Barycenter.IntervalLaunch
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info rectangle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}


abbrev key := ℕ × ℕ × ℕ
def lanes (b t : ℕ) := ⌊(log t)^b⌋₊+1
def requests (b t : ℕ) : Finset key :=
  range (lanes b t) ×ˢ range (lanes b t) ×ˢ range (18*lanes b t)
def strip (b t : ℕ) (z : key) := (slice t).filter fun p =>
  p%z.1 = z.2.1 ∧ p*lanes b t/t = z.2.2
def keyOf (b t p d : ℕ) : key := (d,p%d,p*lanes b t/t)

lemma requests_size (b : ℕ) (hl : 144 ≤ log t) :
    ((requests b t).card:ℝ) ≤ (log t)^(3*b+1) := by
  have hp : 1 ≤ (log t)^b := one_le_pow₀ (by linarith only [hl])
  have hh : ((lanes b t):ℝ) ≤ 2*(log t)^b := floor_bound hp
  have h₃ := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (lanes b t)) hh 3
  have h₄ := mul_le_mul_of_nonneg_right hl (pow_nonneg (log_natCast_nonneg t) (b*3))
  rw [pow_mul] at h₄
  rw [requests,card_product,card_product,card_range,card_range,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,pow_succ,mul_comm 3 b,pow_mul]
  linarith only [h₃,h₄]

lemma request_ok (ht : 1 ≤ t) (hp : p∈slice t) (hd : 1 ≤ d)
    (hD : (d:ℝ) ≤ (log t)^b) :
    keyOf b t p d ∈ requests b t ∧ p∈strip b t (keyOf b t p d) := by
  have hw : d < lanes b t := Nat.lt_succ_of_le (Nat.le_floor hD)
  have hu := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have hi : p*lanes b t/t < 18*lanes b t := by
    rw [Nat.div_lt_iff_lt_mul ht]
    have hh := Nat.mul_lt_mul_of_pos_right (show p < 18*t by omega)
      (show 0<lanes b t by unfold lanes;omega)
    exact hh.trans_eq (by ring)
  exact ⟨mem_product.mpr ⟨mem_range.mpr hw,mem_product.mpr
    ⟨mem_range.mpr ((Nat.mod_lt p hd).trans hw),mem_range.mpr hi⟩⟩,
    mem_filter.mpr ⟨hp,rfl,rfl⟩⟩

lemma width_bound (ht : 1 ≤ t) (he : s*lanes b t/t = p*lanes b t/t) :
    (Nat.dist p s:ℝ)*(log t)^b < t := by
  let H := lanes b t
  have h₁ : p*H < (p*H/t+1)*t := (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
  have h₂ : s*H < (s*H/t+1)*t := (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
  have h₃ := Nat.div_mul_le_self (p*H) t
  have h₄ := Nat.div_mul_le_self (s*H) t
  change s*H/t=p*H/t at he
  rw [he] at h₂ h₄
  rw [Nat.add_mul,one_mul] at h₁ h₂
  have hh : Nat.dist p s*H < t := by
    unfold Nat.dist
    rw [Nat.add_mul,Nat.sub_mul,Nat.sub_mul]
    omega
  have hu : (log t)^b ≤ (H:ℝ) := by
    unfold H lanes
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans_lt (by exact_mod_cast hh)

lemma strip_info (ht : 1 ≤ t) (hs : s∈strip b t (keyOf b t p d)) :
    s ≡ p [MOD d] ∧ (Nat.dist p s:ℝ)*(log t)^b < t := by
  obtain ⟨_,hx,hy⟩ := mem_filter.mp hs
  exact ⟨hx,width_bound ht hy⟩

#print axioms requests_size
#print axioms request_ok
#print axioms strip_info
end
end Barycenter.PartnerCore

-- multiFinal
namespace Barycenter.PartnerCore
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow Barycenter.IntervalLaunch
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info rectangle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}


def parallel_gaps (d p s e x : ℕ) :=
  let m := 2*(p+s+e)
  let q := plus p e x
  let z := minus p e x
  [q,z,m-q,m-z].Nodup ∧
    Nat.dist (m-q) z = 2*Nat.dist p s ∧ Nat.dist (m-z) q = 2*Nat.dist p s ∧
    m-q ≡ z [MOD 2*d] ∧ m-z ≡ q [MOD 2*d]

lemma parallel_pairs (hne : p≠s) (hd : s ≡ p [MOD d])
    (hx : first_step t (p+s) p e x) : parallel_gaps d p s e x := by
  let m := 2*(p+s+e)
  let q := plus p e x
  let z := minus p e x
  obtain ⟨⟨_,_,h₁,h₂,h₃,h₄⟩,h₅,h₆,_⟩ := hx
  have hq : q < m := (parent_mem.mp h₃).1.1
  have hz : z < m := (parent_mem.mp h₄).1.1
  have hq' : q ≠ m-q := (mem_filter.mp h₅).2.2.2.2.1
  have hz' : z ≠ m-z := (mem_filter.mp h₆).2.2.2.2.1
  change q ≠ z at h₁
  change q+z = 4*p+2*e at h₂
  have hm : m = 2*(p+s+e) := rfl
  change [q,z,m-q,m-z].Nodup ∧ Nat.dist (m-q) z = 2*Nat.dist p s ∧
    Nat.dist (m-z) q = 2*Nat.dist p s ∧ m-q ≡ z [MOD 2*d] ∧ m-z ≡ q [MOD 2*d]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hu : q ≠ m-z := by omega
    have hv : z ≠ m-q := by omega
    have hw : m-q ≠ m-z := by omega
    simp [h₁,hq',hz',hu,hv,hw]
  · unfold Nat.dist;omega
  · unfold Nat.dist;omega
  · apply Nat.ModEq.add_right_cancel' (2*p)
    rw [show m-q+2*p=z+2*s by omega]
    exact (hd.mul_left' 2).add_left z
  apply Nat.ModEq.add_right_cancel' (2*p)
  rw [show m-z+2*p=q+2*s by omega]
  exact (hd.mul_left' 2).add_left q

def nearby (b v B C D t p s d : ℕ) :=
  s ≡ p [MOD d] ∧ (Nat.dist p s:ℝ)*(log t)^b < t ∧
    p≠s ∧ 262144 ≤ p+s ∧ Even (p+s) ∧ p∈parents (p+s) ∧ s∈parents (p+s) ∧
    joint v B C D (8*t) (p+s) ∧
    ∀ e≤1, ∃ X : Finset ℕ, (t:ℝ) ≤ 2097152*(log t)^8*(X.card:ℝ) ∧
      ∀ x∈X, first_step (8*t) (p+s) p e x ∧ first_step (8*t) (p+s) s e x ∧
        parallel_gaps d p s e x

lemma nearby_of (ht : 1 ≤ t) (hs : s∈strip b t (keyOf b t p d))
    (hc : connection v B C D t p s) : nearby b v B C D t p s d := by
  obtain ⟨hd,hD⟩ := strip_info ht hs
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hc
  refine ⟨hd,hD,h₁,h₂,h₃,h₄,h₅,h₆,fun e he => ?_⟩
  obtain ⟨X,hX,hx⟩ := h₇ e he
  exact ⟨X,hX,fun x hu => ⟨(hx x hu).1,(hx x hu).2,parallel_pairs h₁ hd (hx x hu).1⟩⟩

def local_pairs (a b v B C D t : ℕ) (Q : Finset ℕ) :=
  ∀ p∈Q, ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (log t)^b →
    ∃ S ⊆ Q, (t:ℝ) ≤ 134217728*(log t)^(a+3*b+10)*(S.card:ℝ) ∧
      ∀ s∈S, nearby b v B C D t p s d

theorem short_partners (a b v B C D : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ P ⊆ slice t, ∃ Q ⊆ P,
      ((P \ Q).card:ℝ)*(log t)^a ≤ t ∧ local_pairs a b v B C D t Q := by
  filter_upwards [simultaneous a (3*b+1) v B C D key,log_event 144,eventually_ge_atTop 1]
    with t hc hl ht P hp
  obtain ⟨Q,hQ,hx,hq⟩ := hc P hp (requests b t) (requests_size b hl) (strip b t)
  refine ⟨Q,hQ,hx,fun p hp' d hd hd' => ?_⟩
  obtain ⟨h₁,h₂⟩ := request_ok ht (hp (hQ hp')) hd hd'
  obtain ⟨S,hS,hs,h⟩ := hq _ h₁ p (mem_inter.mpr ⟨hp',h₂⟩)
  rw [show a+(3*b+1)+9 = a+3*b+10 by omega] at hs
  exact ⟨S,hS.trans inter_subset_left,hs,fun s hv =>
    nearby_of ht (mem_inter.mp (hS hv)).2 (h s hv)⟩

#print axioms parallel_pairs
#print axioms short_partners
end
end Barycenter.PartnerCore
namespace Barycenter.PartnerCore
open Finset Filter Real Barycenter.P2Rows Barycenter.Shadow Barycenter.IntervalLaunch
open RowsPrime (line)
open Diagonal (slice rich scarce distances distance_info rectangle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {t i j p s u h d r b a n m x e q k v B C D : ℕ} {P Q J : Finset ℕ}


theorem short_progression (a b k v B C D : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u h d r : ℕ, 16*t ≤ u → u+h ≤ 17*t →
      (t:ℝ) ≤ h*(log t)^k → 1 ≤ d → (d:ℝ) ≤ (log t)^k → r.Coprime d →
      let P := line u h d r
      ∃ Q ⊆ P, ((P \ Q).card:ℝ)*(log t)^a ≤ P.card ∧
        local_pairs (a+(k*2+2)) b v B C D t Q := by
  filter_upwards [short_partners (a+(k*2+2)) b v B C D,RowSpectrum.long_count k,log_event 1]
    with t hc hl ht u h d r hu hu' hh hd hd' hr
  let P := line u h d r
  have hs : P ⊆ slice t := by
    intro p hp
    obtain ⟨h₁,h₂,_⟩ := mem_filter.mp hp
    have := mem_Ioc.mp h₁
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,h₂⟩
  obtain ⟨Q,hQ,hv,hq⟩ := hc P hs
  have hm := hl u h d r (by omega) (by omega) hh hd hd' hr
  rw [pow_add,←mul_assoc] at hv
  have hp : 0<log t := by linarith only [ht]
  exact ⟨Q,hQ,le_of_mul_le_mul_right (hv.trans hm) (by positivity),hq⟩

theorem short_primes (a b v B C D : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ Q ⊆ slice t,
      ((slice t \ Q).card:ℝ)*(log t)^a ≤ (slice t).card ∧
      local_pairs (a+2) b v B C D t Q := by
  filter_upwards [short_progression a b 0 v B C D] with t hc
  have he : line (16*t) t 1 0 = slice t := by
    ext p
    simp only [RowsPrime.line,Diagonal.slice,mem_filter,mem_Ioc,
      show 16*t+t=17*t by omega,Nat.ModEq,Nat.mod_one,and_true]
  have h := hc (16*t) t 1 0 le_rfl (by omega) (by simp) (by decide)
    (by simp) (by decide)
  rw [he] at h
  exact h

#print axioms short_progression
#print axioms short_primes
end
end Barycenter.PartnerCore
