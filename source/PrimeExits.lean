import PrimeTower
import PrimeIntervals
namespace Barycenter.Tower
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {X D a b p s n x y d k h : ℕ} {P Q : Finset ℕ} {Δ : ℕ → ℕ}

open Diagonal Real
def BothTree : ℕ → ℕ → ℕ → Finset ℕ → (ℕ → ℕ) → Prop
  | 0,X,D,P,_ => ∀ x∈P,Member X D x
  | h+1,X,D,P,Δ => (∀ x∈P,Member X D x) ∧
      (∀ p∈P,∀ s∈P, Exact (p+s) 0 p) ∧
      ∃ Q, Down P Q (Δ 0) ∧ BothTree h (2*X) (4*D) Q (fun j => Δ (j+1))

def BothTrack : ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → Bool) → Prop
  | 0,n,p,_,_ => Pair n p ∧ Mid n p
  | h+1,n,p,Δ,σ =>
    Pair n p ∧ Mid n p ∧ Exact n 0 p ∧
      let m := 2*n+2
      let q := 2*p+1+Δ 0
      let r := 2*p+1-Δ 0
      Pair m q ∧ Pair m r ∧ Mid m q ∧ Mid m r ∧ q≠r ∧ q+r=4*p+2 ∧
      BothTrack h m (if σ 0 then q else r) (fun j => Δ (j+1)) (fun j => σ (j+1))

lemma on_both (H : BothTree h X D P Δ) : ∀ x∈P,Member X D x := by
  cases h
  · exact H
  exact H.1

theorem both_track (H : BothTree h X D P Δ) (hp : p∈P) (hs : s∈P) (σ : ℕ → Bool) :
    BothTrack h (p+s) p Δ σ := by
  induction h generalizing X D P Δ p s σ with
  | zero => exact parents (on_both H _ hp) (on_both H _ hs)
  | succ h ih =>
    have hx := parents (on_both H _ hp) (on_both H _ hs)
    obtain ⟨_,hzero,Q,hd,H'⟩ := H
    obtain ⟨hq,hr⟩ := hd.2 _ hp
    obtain ⟨ha,hb⟩ := hd.2 _ hs
    have ht := on_both H'
    have h₀ := hd.1
    have h₁ := (ht _ hr).2.2.1.pos
    have h₂ := (ht _ hb).2.2.1.pos
    have h₃ : (2*p+1+Δ 0)+(2*s+1-Δ 0) = 2*(p+s)+2 := by omega
    have h₄ : (2*p+1-Δ 0)+(2*s+1+Δ 0) = 2*(p+s)+2 := by omega
    have hu := parents (ht _ hq) (ht _ hb)
    have hv := parents (ht _ hr) (ht _ ha)
    rw [h₃] at hu
    rw [h₄] at hv
    refine ⟨hx.1,hx.2,hzero _ hp _ hs,hu.1,hv.1,hu.2,hv.2,by omega,by omega,?_⟩
    split
    · rw [←h₃]
      exact ih H' hq hb _
    rw [←h₄]
    exact ih H' hr ha _
lemma named {S : Finset (ℕ × ℕ)} (H : BothTree h (2*X) (4*D) Q Δ)
    (hD : 0 < D) (hk : 0 < k) (hk' : 2*D ≤ X)
    (hs : ∀ v∈S,ready Q v) (hsize : X/(2*D)*k ≤ S.card) :
    ∃ d : ℕ, ∃ P : Finset ℕ, 0 < d ∧ d ≤ X ∧ 2*D ∣ d ∧ k ≤ P.card ∧
      ((∀ x∈P,Member X D x) ∧ Down P Q d) ∧
      ∃ v∈S,step v=d := by
  let f := fun v => step v/(2*D)
  have hd₀ : 0 < 2*D := by omega
  have hj (v : ℕ × ℕ) (hv : v∈S) : f v ∈ Icc 1 (X/(2*D)) := by
    obtain ⟨_,hd,hp,hu,_⟩ := decode (on_both H) (hs v hv)
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hd) hd₀,Nat.div_le_div_right hu⟩
  have hi : (Icc 1 (X/(2*D))).Nonempty :=
    ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.div_pos hk' hd₀⟩⟩
  obtain ⟨a,_,ha⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (n:=k) hj hi
    (by simpa [Nat.card_Icc] using hsize)
  let T := S.filter fun v => f v=a
  have hg (v : ℕ × ℕ) (hv : v∈T) : step v=2*D*a := by
    obtain ⟨hx,he⟩ := mem_filter.mp hv
    rw [←he]
    exact (Nat.mul_div_cancel' (decode (on_both H) (hs _ hx)).2.1).symm
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < T.card from hk.trans_le ha)
  have hd := hg v hv
  obtain ⟨_,_,h₀,h₁,_⟩ := decode (on_both H) (hs v (mem_filter.mp hv).1)
  rw [hd] at h₀ h₁
  refine ⟨2*D*a,T.image up,h₀,h₁,dvd_mul_right ..,?_,?_,v,(mem_filter.mp hv).1,hd⟩
  · rw [card_image_of_injOn]
    · exact ha
    intro b hb c hc heq
    obtain ⟨_,_,_,_,h₁,h₂⟩ := decode (on_both H) (hs b (mem_filter.mp hb).1)
    obtain ⟨_,_,_,_,h₃,h₄⟩ := decode (on_both H) (hs c (mem_filter.mp hc).1)
    rw [hg b hb,heq] at h₁ h₂
    rw [hg c hc] at h₃ h₄
    exact Prod.ext (h₁.symm.trans h₃) (h₂.symm.trans h₄)
  refine ⟨?_,h₀,?_⟩
  · intro i hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    exact (decode (on_both H) (hs _ (mem_filter.mp hb).1)).1
  · intro i hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    have hq := hs b (mem_filter.mp hb).1
    obtain ⟨_,_,_,_,hx,hy⟩ := decode (on_both H) hq
    rw [hg b hb] at hx hy
    simpa only [ite_true,hx,hy] using And.intro hq.1 hq.2.1

end
end Barycenter.Tower
namespace Barycenter.Tower
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {X D a b p s n x y d k h : ℕ} {P Q : Finset ℕ} {Δ : ℕ → ℕ}

open Diagonal Real
variable {U F : Finset ℕ}
def pool (X : ℕ) (P : Finset ℕ) := P ∩ rich X

lemma pool_loss (hX : 1 ≤ X) (hp : ∀ p∈P,Member X D p) :
    P.card ≤ (pool X P).card+(scarce (48*X)).card+2 := by
  have hs : P ⊆ pool X P ∪ (slice X \ rich X) ∪ ({16*X-1,16*X}:Finset ℕ) := by
    intro p h
    obtain ⟨h₁,h₂,h₃,_⟩ := hp p h
    by_cases hb : 16*X < p
    · apply mem_union_left
      by_cases he : p∈rich X
      · exact mem_union_left _ (mem_inter.mpr ⟨h,he⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨hb,by omega⟩,h₃⟩,he⟩)
    apply mem_union_right
    simp only [mem_insert,mem_singleton];omega
  have hc : ({16*X-1,16*X}:Finset ℕ).card ≤ 2 := by
    simpa using card_insert_le (16*X-1) ({16*X}:Finset ℕ)
  exact (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans
      (Nat.add_le_add le_rfl (RowSpectrum.lost_card hX))) hc))

def keep (X : ℕ) (P : Finset ℕ) (d : ℕ) :=
  (pool X P).filter fun p => d∈distances (48*X) p 0

lemma zero_choice (hX : 1 ≤ X) (hp : ∀ p∈P,Member X D p)
    (hu : ∀ p∈P,distances (48*X) p 0 ⊆ U) (hU : U.Nonempty)
    (hf : 32*(F.card:ℝ)*(log (48*X:ℕ))^2 ≤ (48*X:ℕ))
    (hm : (scarce (48*X)).card+2 < P.card) :
    ∃ d∈U, d∉F ∧ ((pool X P).card:ℝ)*((48*X:ℕ):ℝ) ≤
      32*(log (48*X:ℕ))^2*U.card*((keep X P d).card:ℝ) ∧
      (∀ p∈keep X P d,∀ s∈keep X P d,Exact (p+s) 0 p) := by
  let N := 48*X
  have hn : 1 < N := by unfold N;omega
  have hn₀ : 0 < (N:ℝ) := by positivity
  let L := log N
  have hl : 0 < L := log_pos (by exact_mod_cast hn)
  let V := fun p => distances N p 0 \ F
  have hsub (p : ℕ) (h : p∈pool X P) : V p ⊆ U :=
    (sdiff_subset ..).trans (hu _ (mem_inter.mp h).1)
  have hsize (p : ℕ) (h : p∈pool X P) : (N:ℝ) ≤ 32*L^2*((V p).card:ℝ) := by
    have h₀ := (mem_filter.mp (mem_inter.mp h).2).2.1
    have hs : (N:ℝ) ≤ 16*(distances N p 0).card*L^2 := by
      rw [distance_card,show 4*p+2*0=4*p by omega]
      exact le_of_not_gt h₀
    have hc : ((distances N p 0).card:ℝ) ≤ ((V p).card:ℝ)+F.card := by
      exact_mod_cast card_le_card_sdiff_add_card (s:=distances N p 0) (t:=F)
    change 32*(F.card:ℝ)*L^2 ≤ N at hf
    linarith only [hf,hs,mul_le_mul_of_nonneg_right hc (sq_nonneg L)]
  let W := 32*L^2*U.card/(N:ℝ)
  have hw : 0 ≤ W := by unfold W;positivity
  obtain ⟨d,hd,hg⟩ := popular (pool X P) U hU V hsub W hw (by
    intro p hh
    unfold W
    rw [div_mul_eq_mul_div,le_div_iff₀ hn₀]
    linarith only [mul_le_mul_of_nonneg_right (hsize p hh) (Nat.cast_nonneg U.card)])
  have hne : 0 < (pool X P).card := by have := pool_loss hX hp;omega
  have hd₀ : d∉F := by
    intro hh
    have hz : (pool X P).filter (fun p => d∈V p) = ∅ := by
      ext i
      simp [V,hh]
    rw [hz,card_empty,Nat.cast_zero,mul_zero] at hg
    exact (by exact_mod_cast hne : 0 < ((pool X P).card:ℝ)).not_ge hg
  have hkeep : (pool X P).filter (fun p => d∈V p) = keep X P d := by
    ext i
    simp [V,hd₀,keep,N]
  rw [hkeep] at hg
  unfold W at hg
  rw [div_mul_eq_mul_div,le_div_iff₀ hn₀] at hg
  refine ⟨d,hd,hd₀,hg,?_⟩
  intro p hx s hy
  have sub {i : ℕ} (hi : i∈keep X P d) : i∈slice X :=
    (mem_filter.mp (mem_inter.mp (mem_filter.mp hi).1).2).1
  exact cross_exact (sub hx) (sub hy) (by decide) (mem_filter.mp hx).2 (mem_filter.mp hy).2
end
end Barycenter.Tower
namespace Barycenter.Tower
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {X D a b p s n x y d k h : ℕ} {P Q : Finset ℕ} {Δ : ℕ → ℕ}

open Real Diagonal
variable {A z : ℕ} {U F : Finset ℕ}

theorem two_branches (H : BothTree h (2*X) (4*D) Q Δ)
    (hD : 0 < D) (hk : (scarce (48*X)).card+2 < k) (hk' : 2*D ≤ X)
    (hz : Triple.ready X A z) (F : Finset ℕ)
    (hr : Triple.scaleD X A*(Q.card:ℝ) +
      4*log X*((2*(X/(2*D)*k+Q.card*F.card)+Q.card:ℕ):ℝ) < (roughPairs Q z).card)
    (hu : ∀ p : ℕ,Member X D p → distances (48*X) p 0 ⊆ U)
    (hU : U.Nonempty)
    (bad : ℕ → Finset ℕ)
    (hb : ∀ d : ℕ, 0 < d → d ≤ X → d∉F →
      32*((bad d).card:ℝ)*(log (48*X:ℕ))^2 ≤ (48*X:ℕ)) :
    ∃ d v : ℕ, ∃ P : Finset ℕ, 0 < d ∧ d ≤ X ∧ 2*D ∣ d ∧ d∉F ∧
      v∈U ∧ v∉bad d ∧
      ((k-((scarce (48*X)).card+2):ℕ):ℝ)*((48*X:ℕ):ℝ) ≤
        32*(log (48*X:ℕ))^2*U.card*(P.card:ℝ) ∧
      (∀ p∈P,v∈distances (48*X) p 0) ∧
      BothTree (h+1) X D P (fun i => if i=0 then d else Δ (i-1)) := by
  have hq := on_both H
  have hl : X/(2*D)*k ≤ (cleanPairs Q F).card := by
    by_contra! he
    have hc : (primePairs Q).card ≤ 2*(X/(2*D)*k+Q.card*F.card)+Q.card :=
      (allowance hq F).trans (by omega)
    have hp : 0 ≤ 4*log X := mul_nonneg (by norm_num) (log_natCast_nonneg _)
    exact hr.not_ge ((from_rough hq hz).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hp)))
  obtain ⟨d,P,h₀,h₁,h₂,h₃,⟨hp,hp'⟩,x,hx,hd⟩ := named H hD (by omega : 0 < k) hk'
    (fun _ h => ready_ordered (mem_filter.mp h).1) hl
  have hd' : d∉F := by rw [←hd];exact (mem_filter.mp hx).2
  obtain ⟨v,hv,hv',hs,hall⟩ := zero_choice (by omega) hp
    (fun p h => hu p (hp p h)) hU (hb d h₀ h₁ hd') (by omega)
  refine ⟨d,v,keep X P v,h₀,h₁,h₂,hd',hv,hv',?_,fun _ h => (mem_filter.mp h).2,?_⟩
  · have hsize := pool_loss (by omega) hp
    exact le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show k-((scarce (48*X)).card+2) ≤ (pool X P).card by omega))
      (Nat.cast_nonneg _)) hs
  have sub : keep X P v ⊆ P := fun _ h => (mem_inter.mp (mem_filter.mp h).1).1
  refine ⟨fun _ h => hp _ (sub h),hall,Q,⟨h₀,fun _ h => hp'.2 _ (sub h)⟩,?_⟩
  simpa using H
end
end Barycenter.Tower
#print axioms Barycenter.Tower.both_track
#print axioms Barycenter.Tower.named
#print axioms Barycenter.Tower.pool_loss
#print axioms Barycenter.Tower.zero_choice
#print axioms Barycenter.Tower.two_branches
