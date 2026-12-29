import TowerBridge
import TowerCollision
namespace Barycenter.Tower
open Finset Diagonal Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
variable {X D A z k T Z m h d v : ℕ} {P Q U F L : Finset ℕ} {Δ : ℕ → ℕ}
variable {E : ∀ p : ℕ,Finset (ZMod p)}

theorem two_named (H : BothTree h (2*X) (4*D) Q Δ)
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
      Down P Q d ∧ BothTree (h+1) X D P (fun i => if i=0 then d else Δ (i-1)) := by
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
  have hdown : Down (keep X P v) Q d := ⟨h₀,fun _ h => hp'.2 _ (sub h)⟩
  refine ⟨hdown,fun _ h => hp _ (sub h),hall,Q,⟨h₀,fun _ h => hp'.2 _ (sub h)⟩,?_⟩
  simpa using H
end
end Barycenter.Tower
namespace Barycenter.Tower
open Finset Diagonal Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
variable {X D A z k T Z m h d v : ℕ} {P Q U F L : Finset ℕ} {Δ : ℕ → ℕ}
variable {E : ∀ p : ℕ,Finset (ZMod p)}

open TowerMoment
def sites (L : Finset ℕ) (E : ∀ p : ℕ,Finset (ZMod p)) (d : ℕ) :=
  TowerMoment.keep L (collision E) d
def first (E : ∀ p : ℕ,Finset (ZMod p)) (d : ℕ) := fun p => nextClasses (E p) d
def sites2 (L : Finset ℕ) (E : ∀ p : ℕ,Finset (ZMod p)) (d v : ℕ) :=
  TowerMoment.keep (sites L E d) (branchLoss (first E d)) v
def second (E : ∀ p : ℕ,Finset (ZMod p)) (d v : ℕ) :=
  fun p => branchClasses (first E d p) v

lemma first_mask (hp : ∀ p∈L,p.Prime) (ht : ∀ p∈L,2 < p)
    (hf : mask L E m) (d : ℕ) : mask (sites L E d) (first E d) (2*m+1) := by
  intro p h
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  exact (next_size (hp _ h₁) (ht _ h₁) (E:=E p) h₂).trans (by rw [hf _ h₁])

lemma first_sub (L : Finset ℕ) (E : ∀ p : ℕ,Finset (ZMod p)) (d : ℕ) :
    sites L E d ⊆ L := keep_subset _ _ _

lemma second_sub (L : Finset ℕ) (E : ∀ p : ℕ,Finset (ZMod p)) (d v : ℕ) :
    sites2 L E d v ⊆ L := (keep_subset _ _ _).trans (first_sub _ _ _)

lemma inherit_avoid (H : BothTree h (2*X) (4*D) Q Δ)
    (hp : ∀ p∈L,p.Prime) (ht : ∀ p∈L,2 < p) (hz : ∀ p∈L,p < X)
    (hf : mask L E m) (ha : avoids L E Q)
    (hP : ∀ x∈P,Member X D x) (hd : Down P Q d)
    (hv : ∀ x∈P,v∈distances (48*X) x 0) :
    mask (sites2 L E d v) (second E d v) (2*m+3) ∧
    avoids (sites2 L E d v) (second E d v) P := by
  have hu (x : ℕ) (hx : x∈P) (p : ℕ) (h : p∈L) : ¬p∣x := by
    have h₁ := (hP x hx).1
    have h₂ := hz _ h
    exact mt (Nat.prime_dvd_prime_iff_eq (hp _ h) (hP _ hx).2.2.1).mp (by omega)
  have he (x : ℕ) (hx : x∈P) : d ≤ 2*x+1 ∧ 2*x+1+d∈Q ∧ 2*x+1-d∈Q := by
    have h₁ := ((on_both H _ (hd.2 x hx).2).2.2.1).pos
    exact ⟨by omega,hd.2 _ hx⟩
  obtain ⟨h₀,h₁⟩ := lift_next hp ht hf ha hu he
  have hl := first_sub L E d
  refine lift_branch (fun p h => hp _ (hl h)) (fun p h => ht _ (hl h)) h₀ h₁ ?_
  intro x hx
  obtain ⟨_,h₂,h₃,h₄,h₅⟩ := distance_info (hv _ hx)
  simp only [Nat.add_zero] at h₂ h₃ h₄ h₅
  refine ⟨h₃.le,?_⟩
  intro p h
  have hh := hp _ (hl h)
  have hg := hz _ (hl h)
  have hi := (hP _ hx).1
  exact ⟨mt (Nat.prime_dvd_prime_iff_eq hh h₄).mp (by omega),
    mt (Nat.prime_dvd_prime_iff_eq hh h₅).mp (by omega)⟩
end
end Barycenter.Tower
namespace Barycenter.Tower
open Finset Diagonal Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
variable {X D A z k T Z m h d v : ℕ} {P Q U F L : Finset ℕ} {Δ : ℕ → ℕ}
variable {E : ∀ p : ℕ,Finset (ZMod p)}

open TowerMoment
def forbid1 (L : Finset ℕ) (E : ∀ p : ℕ,Finset (ZMod p)) (X : ℕ) :=
  steep L (collision E) (X+1)
def forbid2 (L : Finset ℕ) (E : ∀ p : ℕ,Finset (ZMod p)) (X d : ℕ) :=
  steep (sites L E d) (branchLoss (first E d)) (48*X+1)
def cap (N J T Z : ℕ) : ℝ := N*((J:ℝ)/T)^T + (J*(1+log Z))^T

lemma inherit_gain (hp : ∀ p∈L,p.Prime) (hm : ∀ p∈L,2*m ≤ p)
    (hd : d∉forbid1 L E X) (hv : v∉forbid2 L E X d) (hx : d ≤ X) (hx' : v ≤ 48*X) :
    sieveGain L m ≤ sieveGain (sites2 L E d v) m * exp (8*m) := by
  have h₁ := bound_drop hp hm (F:=collision E) (N:=X+1) hd (by omega)
  have hs := first_sub L E d
  have h₂ := bound_drop (fun p h => hp p (hs h)) (fun p h => hm p (hs h))
    (F:=branchLoss (first E d)) (N:=48*X+1) hv (by omega)
  refine h₁.trans ((mul_le_mul_of_nonneg_right h₂ (exp_pos _).le).trans_eq ?_)
  rw [mul_assoc,←exp_add,show (4:ℝ)*m+4*m=8*m by ring]
  rfl

lemma forbidden_caps (hp : ∀ p∈L,p.Prime) (ht : ∀ p∈L,T < p) (ht' : 2 ≤ T)
    (hz : ∀ p∈L,p ≤ Z) (hf : mask L E m) (X : ℕ) :
    ((forbid1 L E X).card:ℝ) ≤ cap (X+1) (m*m+2*m) T Z ∧
    ∀ d, ((forbid2 L E X d).card:ℝ) ≤ cap (48*X+1) (2*(2*m+1)+1) T Z := by
  have ht₀ : 0 < T := by omega
  refine ⟨clash_rare hp ht ht₀ hz hf _,?_⟩
  intro d
  have hs := first_sub L E d
  exact branch_rare (fun p h => hp p (hs h)) (fun p h => ht p (hs h)) ht₀
    (fun p h => hz p (hs h)) (first_mask hp (fun _ h => ht'.trans_lt (ht _ h)) hf d) _
end
end Barycenter.Tower
namespace Barycenter.Tower
open Finset Diagonal Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
variable {X D A z k T Z m h d v : ℕ} {P Q U F L : Finset ℕ} {Δ : ℕ → ℕ}
variable {E : ∀ p : ℕ,Finset (ZMod p)}

open TowerMoment
variable {K R M : ℕ} {W C U₀ R₀ : ℝ}

lemma no_four (hp : ∀ p∈L,p.Prime) (h₂ : ∀ p∈L,2 < p) (hd : ∀ p∈L,¬p∣D) :
    ∀ p∈L,¬p∣4*D := by
  intro p h hi
  have h₀ : p∣2*2 := ((hp p h).dvd_mul.mp hi).resolve_right (hd _ h)
  have h₁ := (hp p h).dvd_mul.mp h₀
  have ht := h₂ p h
  exact (show ¬p∣2 from fun h => ht.not_ge (Nat.le_of_dvd (by decide) h)) (h₁.elim id id)

theorem layer_lower (H : BothTree h (2*X) (4*D) Q Δ)
    (_hx : 1 ≤ X) (hQ : Q.Nonempty) (hz : 1 ≤ z)
    (hp : ∀ p∈L,p.Prime) (ht : ∀ p∈L,T < p) (ht' : 2 ≤ T)
    (hd : ∀ p∈L,¬p∣D) (hm : ∀ p∈L,2*m ≤ p)
    (hf : mask L E m) (ha : avoids L E Q)
    (hsmall : ∀ p∈rest z D,T < p)
    (hr : 1 < R) (hc : 2*sieveLog L m ≤ log R)
    (hs : (2*((34*X/(4*D):ℕ):ℝ)+(2+4*(R:ℝ)^4)*((z^K:ℕ):ℝ))*exp ((K:ℝ)*(2*(m:ℝ)/T))
      ≤ W*Q.card*sieveGain L m)
    (hw : Budget (rest z D) Q.card (34*X) z K M R₀ W C U₀) :
    factorV (rest z D)*(Q.card:ℝ)^2 ≤ 2*(roughPairs Q z).card := by
  have hq := on_both H
  have hl (p : ℕ) (h : p∈rest z D) := Nat.mem_primesLE.mp (mem_filter.mp h).1
  have h₀ : ∀ p∈rest z D,p.Prime := fun p h => (hl p h).2
  have h₁ := no_four h₀ (fun p h => ht'.trans_lt (hsmall _ h)) (D:=D) (fun _ h => (mem_filter.mp h).2)
  have h₂ := no_four hp (fun _ h => ht'.trans_lt (ht _ h)) hd
  apply rough_lower hq hQ hz _ hw
  refine distribution h₀ h₁ hp h₂ hm hr hc (fun _ h => (hsmall _ h).le) (by omega)
    (fun p h => (hl p h).1) hz ?_ ?_ (shape_of_mask hf ha) hs
  · intro x h
    obtain ⟨hx',_,_,hx''⟩ := hq _ h
    exact ⟨by omega,hx''⟩
  intro x h
  have hv := (hq _ h).2.1
  omega
end
end Barycenter.Tower
namespace Barycenter.Tower
open Finset Diagonal Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
variable {X D A z k T Z m h d v : ℕ} {P Q U F L : Finset ℕ} {Δ : ℕ → ℕ}
variable {E : ∀ p : ℕ,Finset (ZMod p)}

open TowerMoment
variable {K R M : ℕ} {W C U₀ R₀ : ℝ}

theorem layer (H : BothTree h (2*X) (4*D) Q Δ)
    (hx : 1 ≤ X) (hQ : Q.Nonempty) (hz : 1 ≤ z)
    (hp : ∀ p∈L,p.Prime) (ht : ∀ p∈L,T < p) (ht' : 2 ≤ T)
    (hd : ∀ p∈L,¬p∣D) (hm : ∀ p∈L,2*m ≤ p)
    (hf : mask L E m) (ha : avoids L E Q)
    (hsmall : ∀ p∈rest z D,T < p)
    (hr : 1 < R) (hc : 2*sieveLog L m ≤ log R)
    (hs : (2*((34*X/(4*D):ℕ):ℝ)+(2+4*(R:ℝ)^4)*((z^K:ℕ):ℝ))*exp ((K:ℝ)*(2*(m:ℝ)/T))
      ≤ W*Q.card*sieveGain L m)
    (hw : Budget (rest z D) Q.card (34*X) z K M R₀ W C U₀)
    (hZ : ∀ p∈L,p ≤ Z) (hZ' : Z < X)
    (hbig : ∀ p∈L,2*(2*m+3) ≤ p) (hD : 0 < D)
    (hk : (scarce (48*X)).card+2 < k) (hk' : 2*D ≤ X)
    (hcompare : Triple.ready X A z)
    (hu : ∀ p : ℕ,Member X D p → distances (48*X) p 0 ⊆ U)
    (hU : U.Nonempty) (humax : ∀ v∈U,v ≤ 48*X)
    (hgap : Triple.scaleD X A*(Q.card:ℝ) +
      4*log X*(2*(((X/(2*D)*k:ℕ):ℝ)+Q.card*cap (X+1) (m*m+2*m) T Z)+Q.card)
        < factorV (rest z D)*(Q.card:ℝ)^2/2)
    (hgap' : 32*cap (48*X+1) (2*(2*m+1)+1) T Z*(log (48*X:ℕ))^2 ≤ (48*X:ℕ)) :
    ∃ d v : ℕ, ∃ P : Finset ℕ, 0 < d ∧ d ≤ X ∧ 2*D ∣ d ∧ v∈U ∧
      ((k-((scarce (48*X)).card+2):ℕ):ℝ)*((48*X:ℕ):ℝ) ≤
        32*(log (48*X:ℕ))^2*U.card*(P.card:ℝ) ∧
      (∀ p∈P,v∈distances (48*X) p 0) ∧ Down P Q d ∧
      BothTree (h+1) X D P (fun i => if i=0 then d else Δ (i-1)) ∧
      mask (sites2 L E d v) (second E d v) (2*m+3) ∧
      avoids (sites2 L E d v) (second E d v) P ∧
      sieveGain L (2*m+3) ≤ sieveGain (sites2 L E d v) (2*m+3) * exp (8*((2*m+3:ℕ):ℝ)) := by
  have hl := layer_lower H hx hQ hz hp ht ht' hd hm hf ha hsmall hr hc hs hw
  obtain ⟨hf₁,hf₂⟩ := forbidden_caps hp ht ht' hZ hf X
  have hcost : Triple.scaleD X A*(Q.card:ℝ) +
      4*log X*((2*(X/(2*D)*k+Q.card*(forbid1 L E X).card)+Q.card:ℕ):ℝ) <
        (roughPairs Q z).card := by
    refine lt_of_le_of_lt ?_ (hgap.trans_le (by linarith only [hl]))
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,
      Nat.cast_mul Q.card (forbid1 L E X).card]
    have hlog : 0 ≤ log X := log_natCast_nonneg _
    gcongr
  have hc₂ (d : ℕ) (_ : 0 < d) (_ : d ≤ X) (_ : d∉forbid1 L E X) :
      32*((forbid2 L E X d).card:ℝ)*(log (48*X:ℕ))^2 ≤ (48*X:ℕ) := by
    refine le_trans ?_ hgap'
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf₂ d) (by norm_num)) (sq_nonneg _)
  obtain ⟨d,v,P,hd₁,hd₂,hd₃,hd₄,hv,hv',hsize,hdis,hdown,hnew⟩ :=
    two_named H hD hk hk' hcompare (forbid1 L E X) hcost hu hU (forbid2 L E X) hc₂
  have he := inherit_avoid H hp (fun _ h => ht'.trans_lt (ht _ h))
    (fun _ h => (hZ _ h).trans_lt hZ') hf ha (on_both hnew) hdown hdis
  exact ⟨d,v,P,hd₁,hd₂,hd₃,hv,hsize,hdis,hdown,hnew,he.1,he.2,
    inherit_gain hp hbig hd₄ hv' hd₂ (humax _ hv)⟩
end
end Barycenter.Tower
#print axioms Barycenter.Tower.two_named
#print axioms Barycenter.Tower.inherit_avoid
#print axioms Barycenter.Tower.inherit_gain
#print axioms Barycenter.Tower.forbidden_caps
#print axioms Barycenter.Tower.layer_lower
#print axioms Barycenter.Tower.layer
