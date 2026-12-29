import RowSpectrum
namespace Barycenter.Tower
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {X D a b p s n x y d k h : ℕ} {P Q : Finset ℕ} {Δ : ℕ → ℕ}

def Member (X D x : ℕ) := 16*X ≤ x+1 ∧ x+1 ≤ 17*X ∧ x.Prime ∧ D ∣ x+1
def Down (P Q : Finset ℕ) (d : ℕ) :=
  0 < d ∧ ∀ x∈P, 2*x+1+d∈Q ∧ 2*x+1-d∈Q
def Tree : ℕ → ℕ → ℕ → Finset ℕ → (ℕ → ℕ) → Prop
  | 0,X,D,P,_ => ∀ x∈P,Member X D x
  | h+1,X,D,P,Δ => (∀ x∈P,Member X D x) ∧
      ∃ Q, Down P Q (Δ 0) ∧ Tree h (2*X) (4*D) Q (fun j => Δ (j+1))

def Track : ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → Bool) → Prop
  | 0,n,p,_,_ => Pair n p ∧ Mid n p
  | h+1,n,p,Δ,σ =>
    Pair n p ∧ Mid n p ∧
      let m := 2*n+2
      let q := 2*p+1+Δ 0
      let r := 2*p+1-Δ 0
      Pair m q ∧ Pair m r ∧ Mid m q ∧ Mid m r ∧ q≠r ∧ q+r=4*p+2 ∧
      Track h m (if σ 0 then q else r) (fun j => Δ (j+1)) (fun j => σ (j+1))

lemma on_tree (H : Tree h X D P Δ) : ∀ x∈P,Member X D x := by
  cases h
  · exact H
  exact H.1

lemma parents (hp : Member X D p) (hs : Member X D s) : Pair (p+s) p ∧ Mid (p+s) p := by
  obtain ⟨h₁,h₂,h₃,_⟩ := hp
  obtain ⟨h₄,h₅,h₆,_⟩ := hs
  exact ⟨⟨by omega,h₃,by simpa using h₆⟩,by unfold Mid;omega⟩

theorem track (H : Tree h X D P Δ) (hp : p∈P) (hs : s∈P) (σ : ℕ → Bool) :
    Track h (p+s) p Δ σ := by
  induction h generalizing X D P Δ p s σ with
  | zero => exact parents (on_tree H _ hp) (on_tree H _ hs)
  | succ h ih =>
    have hx := parents (on_tree H _ hp) (on_tree H _ hs)
    obtain ⟨_,Q,hd,H'⟩ := H
    obtain ⟨hq,hr⟩ := hd.2 _ hp
    obtain ⟨ha,hb⟩ := hd.2 _ hs
    have ht := on_tree H'
    have h₀ := hd.1
    have h₁ := (ht _ hr).2.2.1.pos
    have h₂ := (ht _ hb).2.2.1.pos
    have h₃ : (2*p+1+Δ 0)+(2*s+1-Δ 0) = 2*(p+s)+2 := by omega
    have h₄ : (2*p+1-Δ 0)+(2*s+1+Δ 0) = 2*(p+s)+2 := by omega
    have hu := parents (ht _ hq) (ht _ hb)
    have hv := parents (ht _ hr) (ht _ ha)
    rw [h₃] at hu
    rw [h₄] at hv
    refine ⟨hx.1,hx.2,hu.1,hv.1,hu.2,hv.2,by omega,by omega,?_⟩
    split
    · rw [←h₃]
      exact ih H' hq hb _
    rw [←h₄]
    exact ih H' hr ha _
end
end Barycenter.Tower
namespace Barycenter.Tower
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {X D a b p s n x y d k h : ℕ} {P Q : Finset ℕ} {Δ : ℕ → ℕ}

def up (v : ℕ × ℕ) := (v.1+v.2-2)/4
def step (v : ℕ × ℕ) := (v.1-v.2)/2
def ready (Q : Finset ℕ) (v : ℕ × ℕ) :=
  v.1∈Q ∧ v.2∈Q ∧ v.2<v.1 ∧ (up v).Prime

lemma decode {v : ℕ × ℕ} (hq : ∀ x∈Q,Member (2*X) (4*D) x) (hv : ready Q v) :
    Member X D (up v) ∧ 2*D ∣ step v ∧ 0 < step v ∧ step v ≤ X ∧
    2*up v+1+step v=v.1 ∧ 2*up v+1-step v=v.2 := by
  obtain ⟨hx,hy,hh,hp⟩ := hv
  obtain ⟨h₁,h₂,_,i,hi⟩ := hq _ hx
  obtain ⟨h₃,h₄,_,j,hj⟩ := hq _ hy
  rw [mul_assoc 4 D] at hi hj
  have h₅ : up v+1 = D*i+D*j := by unfold up; omega
  have h₆ : step v = 2*(D*i-D*j) := by unfold step; omega
  refine ⟨⟨by omega,by omega,hp,⟨i+j,by rw [h₅,mul_add]⟩⟩,
    ⟨i-j,by rw [h₆,mul_assoc,Nat.mul_sub D]⟩,by omega,by omega,by omega,by omega⟩

lemma extension {S : Finset (ℕ × ℕ)} (H : Tree h (2*X) (4*D) Q Δ)
    (hD : 0 < D) (hk : 0 < k) (hk' : 2*D ≤ X)
    (hs : ∀ v∈S,ready Q v) (hsize : X/(2*D)*k ≤ S.card) :
    ∃ d : ℕ, ∃ P : Finset ℕ, 0 < d ∧ d ≤ X ∧ 2*D ∣ d ∧ k ≤ P.card ∧
      Tree (h+1) X D P (fun i => if i=0 then d else Δ (i-1)) ∧
      ∃ v∈S,step v=d := by
  let f := fun v => step v/(2*D)
  have hd₀ : 0 < 2*D := by omega
  have hj (v : ℕ × ℕ) (hv : v∈S) : f v ∈ Icc 1 (X/(2*D)) := by
    obtain ⟨_,hd,hp,hu,_⟩ := decode (on_tree H) (hs v hv)
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hd) hd₀,Nat.div_le_div_right hu⟩
  have hi : (Icc 1 (X/(2*D))).Nonempty :=
    ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.div_pos hk' hd₀⟩⟩
  obtain ⟨a,_,ha⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (n:=k) hj hi
    (by simpa [Nat.card_Icc] using hsize)
  let T := S.filter fun v => f v=a
  have hg (v : ℕ × ℕ) (hv : v∈T) : step v=2*D*a := by
    obtain ⟨hx,he⟩ := mem_filter.mp hv
    rw [←he]
    exact (Nat.mul_div_cancel' (decode (on_tree H) (hs _ hx)).2.1).symm
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < T.card from hk.trans_le ha)
  have hd := hg v hv
  obtain ⟨_,_,h₀,h₁,_⟩ := decode (on_tree H) (hs v (mem_filter.mp hv).1)
  rw [hd] at h₀ h₁
  refine ⟨2*D*a,T.image up,h₀,h₁,dvd_mul_right ..,?_,?_,v,(mem_filter.mp hv).1,hd⟩
  · rw [card_image_of_injOn]
    · exact ha
    intro b hb c hc heq
    obtain ⟨_,_,_,_,h₁,h₂⟩ := decode (on_tree H) (hs b (mem_filter.mp hb).1)
    obtain ⟨_,_,_,_,h₃,h₄⟩ := decode (on_tree H) (hs c (mem_filter.mp hc).1)
    rw [hg b hb,heq] at h₁ h₂
    rw [hg c hc] at h₃ h₄
    exact Prod.ext (h₁.symm.trans h₃) (h₂.symm.trans h₄)
  refine ⟨?_,Q,⟨h₀,?_⟩,?_⟩
  · intro i hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    exact (decode (on_tree H) (hs _ (mem_filter.mp hb).1)).1
  · intro i hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    have hq := hs b (mem_filter.mp hb).1
    obtain ⟨_,_,_,_,hx,hy⟩ := decode (on_tree H) hq
    rw [hg b hb] at hx hy
    simpa only [ite_true,hx,hy] using And.intro hq.1 hq.2.1
  simpa using H
end
end Barycenter.Tower
namespace Barycenter.Tower
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {X D a b p s n x y d k h : ℕ} {P Q : Finset ℕ} {Δ : ℕ → ℕ}

open Real AnalyticNumberTheory.AdditiveNumberTheory
open Triple

def expand (N : ℕ) (f : ℕ → ℂ) (i : ℕ) :=
  if i∈(Icc 1 N).image (fun j => 4*j+2) then f ((i-2)/4) else 0

lemma expand_hat (N : ℕ) (f : ℕ → ℂ) (α : ℝ) :
    expSum (expand N f) (Icc 1 (4*N+2)) α =
      e (α*2) * expSum f (Icc 1 N) (4*α) := by
  let S := (Icc 1 N).image (fun j => 4*j+2)
  have hs : S ⊆ Icc 1 (4*N+2) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  simp only [expand,expSum,ite_mul,zero_mul,←sum_filter]
  rw [filter_mem_eq_inter,inter_eq_right.mpr hs]
  change (∑ i∈(Icc 1 N).image (fun j => 4*j+2), f ((i-2)/4)*e (α*i)) = _
  rw [sum_image (by intro i _ j _ h;change 4*i+2=4*j+2 at h;omega),mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show (4*j+2-2)/4=j by omega]
  push_cast
  rw [show α*(4*j+2) = α*2+4*α*j by ring,e_add]
  ring

lemma pullback {N : ℕ} {H : ℝ} (hs : Q ⊆ Icc 1 (4*N+2))
    (hq : ∀ x∈Q,∀ y∈Q,x+y∈(Icc 1 N).image (fun j => 4*j+2))
    (f : ℕ → ℂ) (hf : ∀ α : ℝ, ‖expSum f (Icc 1 N) α‖ ≤ H) :
    ‖∑ x∈Q,∑ y∈Q,f ((x+y-2)/4)‖ ≤ H*(Q.card:ℝ) := by
  have hs' (x : ℕ) (hx : x∈Q) (y : ℕ) (hy : y∈Q) : x+y∈Icc 1 (4*N+2) := by
    obtain ⟨j,hj,he⟩ := mem_image.mp (hq x hx y hy)
    have := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hα (α : ℝ) : ‖expSum (expand N f) (Icc 1 (4*N+2)) α‖ ≤ H := by
    rw [expand_hat,norm_mul,norm_e,one_mul]
    exact hf _
  have h := RowSpectrum.pair_spectrum hs hs' (by omega) (expand N f) (fun _ _ => hα _)
  refine le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z‖) ?_)) h
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  simp [expand,hq x hx y hy]
end
end Barycenter.Tower
namespace Barycenter.Tower
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {X D a b p s n x y d k h : ℕ} {P Q : Finset ℕ} {Δ : ℕ → ℕ}

open Real AnalyticNumberTheory.AdditiveNumberTheory
open Triple
variable {A z : ℕ}

def roughPairs (Q : Finset ℕ) (z : ℕ) := (Q ×ˢ Q).filter fun v => avoid z.primesLE (up v)
def primePairs (Q : Finset ℕ) := (Q ×ˢ Q).filter fun v => (up v).Prime
def tally (Q : Finset ℕ) (f : ℕ → ℂ) := ∑ v∈Q ×ˢ Q,f (up v)

lemma grid_up (hx : Member (2*X) (4*D) x) (hy : Member (2*X) (4*D) y) :
    up (x,y)∈whole X ∧ 4*up (x,y)+2=x+y := by
  obtain ⟨h₁,h₂,h₃,i,hi⟩ := hx
  obtain ⟨h₄,h₅,h₆,j,hj⟩ := hy
  rw [mul_assoc 4 D] at hi hj
  have := h₃.two_le
  unfold up
  simp only
  exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩

lemma tally_gap (hq : ∀ x∈Q,Member (2*X) (4*D) x)
    (hz : Triple.ready X A z) :
    ‖tally Q (rwgt z.primesLE) - tally Q (pwgt z)‖ ≤ scaleD X A*(Q.card:ℝ) := by
  have hs : Q ⊆ Icc 1 (4*(32*X)+2) := by
    intro i hi
    obtain ⟨_,hu,hp,_⟩ := hq i hi
    exact mem_Icc.mpr ⟨hp.pos,by omega⟩
  have h₁ (x : ℕ) (hx : x∈Q) (y : ℕ) (hy : y∈Q) :
      x+y ∈ (Icc 1 (32*X)).image (fun j => 4*j+2) :=
    mem_image.mpr ⟨up (x,y),grid_up (hq x hx) (hq y hy)⟩
  have hf (α : ℝ) :
      ‖expSum (rwgt z.primesLE - pwgt z) (Icc 1 (32*X)) α‖ ≤ scaleD X A := by
    simp only [expSum,Pi.sub_apply,sub_mul,sum_sub_distrib]
    exact hz.2.2.2.2 (32*X) (by omega) le_rfl α
  have he := pullback hs h₁ _ hf
  simpa only [tally,sum_product,up,Pi.sub_apply,sum_sub_distrib] using he

lemma prime_cost (hq : ∀ x∈Q,Member (2*X) (4*D) x)
    (hz : Triple.ready X A z) :
    ‖tally Q (pwgt z)‖ ≤ 4*log X*((primePairs Q).card:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  have hf (v : ℕ × ℕ) (hv : v∈Q ×ˢ Q) :
      ‖pwgt z (up v)‖ ≤ if (up v).Prime then 4*log X else 0 := by
    split
    · exact psmall hz.1 z _ (grid_up (hq _ (mem_product.mp hv).1) (hq _ (mem_product.mp hv).2)).1
    next h => simp [pwgt,primeOnly,h]
  refine (sum_le_sum hf).trans_eq ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem from_rough (hq : ∀ x∈Q,Member (2*X) (4*D) x)
    (hz : Triple.ready X A z) :
    ((roughPairs Q z).card:ℝ) ≤ scaleD X A*(Q.card:ℝ) +
        4*log X*((primePairs Q).card:ℝ) := by
  have hh : tally Q (rwgt z.primesLE) = ((roughPairs Q z).card:ℂ) := by
    simp only [tally,rwgt,←sum_filter,sum_const,nsmul_eq_mul,mul_one,roughPairs]
  rw [←Complex.norm_natCast,←hh]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (tally_gap hq hz) (prime_cost hq hz))
end
end Barycenter.Tower
namespace Barycenter.Tower
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {X D a b p s n x y d k h : ℕ} {P Q : Finset ℕ} {Δ : ℕ → ℕ}

open Real
variable {A z : ℕ}

def ordered (Q : Finset ℕ) := (primePairs Q).filter fun v => v.2<v.1

lemma order_size (Q : Finset ℕ) :
    (primePairs Q).card ≤ (ordered Q).card+(ordered Q).card+Q.card := by
  have hs : primePairs Q ⊆ ordered Q ∪ (ordered Q).image Prod.swap ∪ Q.image (fun x => (x,x)) := by
    rintro ⟨i,j⟩ hx
    obtain ⟨hij,hh⟩ := mem_filter.mp hx
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    rcases lt_trichotomy j i with he|he|he
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,he⟩))
    · subst j;exact mem_union_right _ (mem_image.mpr ⟨i,hi,rfl⟩)
    have hp : (up (j,i)).Prime := by simpa [up,add_comm] using hh
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨(j,i),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,hp⟩,he⟩,rfl⟩))
  exact (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add le_rfl card_image_le)) card_image_le))

lemma ready_ordered {v : ℕ × ℕ} (hv : v∈ordered Q) : ready Q v := by
  obtain ⟨h,hv⟩ := mem_filter.mp hv
  obtain ⟨hs,hp⟩ := mem_filter.mp h
  exact ⟨(mem_product.mp hs).1,(mem_product.mp hs).2,hv,hp⟩

def cleanPairs (Q F : Finset ℕ) := (ordered Q).filter fun v => step v∉F

lemma allowance (hq : ∀ x∈Q,Member (2*X) (4*D) x) (F : Finset ℕ) :
    (primePairs Q).card ≤ 2*((cleanPairs Q F).card+Q.card*F.card)+Q.card := by
  let E := (ordered Q).filter fun v => step v∈F
  have hx : E.card ≤ (Q ×ˢ F).card := by
    apply card_le_card_of_injOn (fun v => (v.1,step v))
    · intro v hv
      exact mem_product.mpr ⟨(ready_ordered (mem_filter.mp hv).1).1,(mem_filter.mp hv).2⟩
    intro b hb c hc he
    have h₀ := congrArg Prod.fst he
    have h₁ := congrArg Prod.snd he
    change b.1=c.1 at h₀
    change step b=step c at h₁
    obtain ⟨_,_,_,_,h₂,h₃⟩ := decode hq (ready_ordered (mem_filter.mp hb).1)
    obtain ⟨_,_,_,_,h₄,h₅⟩ := decode hq (ready_ordered (mem_filter.mp hc).1)
    exact Prod.ext h₀ (by omega)
  rw [card_product] at hx
  have hy : E.card+(cleanPairs Q F).card=(ordered Q).card :=
    card_filter_add_card_filter_not ..
  have := order_size Q
  omega

theorem extend_from_sieve (H : Tree h (2*X) (4*D) Q Δ)
    (hD : 0 < D) (hk : 0 < k) (hk' : 2*D ≤ X)
    (hz : Triple.ready X A z) (F : Finset ℕ)
    (hr : Triple.scaleD X A*(Q.card:ℝ) +
      4*log X*((2*(X/(2*D)*k+Q.card*F.card)+Q.card:ℕ):ℝ) < (roughPairs Q z).card) :
    ∃ d : ℕ, ∃ P : Finset ℕ, 0 < d ∧ d ≤ X ∧ 2*D ∣ d ∧ d∉F ∧ k ≤ P.card ∧
      Tree (h+1) X D P (fun i => if i=0 then d else Δ (i-1)) := by
  have hq := on_tree H
  have hl : X/(2*D)*k ≤ (cleanPairs Q F).card := by
    by_contra! he
    have hc : (primePairs Q).card ≤ 2*(X/(2*D)*k+Q.card*F.card)+Q.card :=
      (allowance hq F).trans (by omega)
    have hp : 0 ≤ 4*log X := mul_nonneg (by norm_num) (log_natCast_nonneg _)
    exact hr.not_ge ((from_rough hq hz).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hp)))
  obtain ⟨d,P,h₀,h₁,h₂,h₃,h₄,v,hv,hd⟩ := extension H hD hk hk'
    (fun _ h => ready_ordered (mem_filter.mp h).1) hl
  exact ⟨d,P,h₀,h₁,h₂,by rw [←hd];exact (mem_filter.mp hv).2,h₃,h₄⟩
end
end Barycenter.Tower
#print axioms Barycenter.Tower.track
#print axioms Barycenter.Tower.decode
#print axioms Barycenter.Tower.extension
#print axioms Barycenter.Tower.pullback
#print axioms Barycenter.Tower.from_rough
#print axioms Barycenter.Tower.allowance
#print axioms Barycenter.Tower.extend_from_sieve
