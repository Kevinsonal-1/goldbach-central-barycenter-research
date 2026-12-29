import TowerDistance
import TowerDistribution
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {P S : Finset ℕ} {N J r T D : ℕ} {F : ∀ p : ℕ,Finset (ZMod p)}

def loss (F : ∀ p : ℕ,Finset (ZMod p)) (D p x : ℕ) : ℝ :=
  if ¬p ∣ D ∧ (x:ZMod p)∈F p then 1/(p:ℝ) else 0

def lack (P : Finset ℕ) (F : ∀ p : ℕ,Finset (ZMod p)) (D x : ℕ) : ℝ :=
  ∑ p∈P,loss F D p x

def row {p : ℕ} (S : Finset ℕ) (a : ZMod p) := S.filter fun x : ℕ => (x:ZMod p)=a

def through (S : Finset ℕ) (D : ℕ) := ∀ x∈S,∀ y∈S,D ∣ x-y

lemma through_card (hs : S ⊆ range N) (hd : 0 < D) (h : through S D) :
    (S.card:ℝ) ≤ (N:ℝ)/D+1 := by
  by_cases hn : S.Nonempty
  · obtain ⟨u,A,ha,he,_⟩ := divide_set (fun x hx => mem_range.mp (hs hx)) h hn
    rw [←he]
    have hh := card_le_card ha
    rw [card_range] at hh
    have ht := (Nat.cast_le (α:=ℝ)).mpr hh
    rw [Nat.cast_add,Nat.cast_one] at ht
    exact ht.trans (add_le_add
      ((le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<D)).mpr
        (by exact_mod_cast Nat.div_mul_le_self N D)) le_rfl)
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
  positivity

lemma through_row (h : through S D) {p : ℕ} (hp : p.Prime) (hn : ¬p∣D)
    (a : ZMod p) : through (row S a) (D*p) := by
  intro x hx y hy
  obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
  apply (hp.coprime_iff_not_dvd.mpr hn).symm.mul_dvd_of_dvd_of_dvd (h _ hx₁ _ hy₁)
  by_cases he : y ≤ x
  · rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub he,hx₂,hy₂,sub_self]
  rw [Nat.sub_eq_zero_of_le (not_le.mp he).le]
  exact dvd_zero _

lemma loss_drop (hp : ∀ p∈P,p.Prime) {p : ℕ} (hq : p∈P) (D x : ℕ)
    (F : ∀ p : ℕ,Finset (ZMod p)) :
    lack P F D x ≤ lack P F (D*p) x + 1/(p:ℝ) := by
  unfold lack
  rw [←sum_erase_add _ _ hq,←sum_erase_add P (fun q => loss F (D*p) q x) hq]
  have he (q : ℕ) (h : q∈P.erase p) : loss F D q x = loss F (D*p) q x := by
    obtain ⟨hne,hin⟩ := mem_erase.mp h
    have hnd : ¬q∣p := mt (Nat.prime_dvd_prime_iff_eq (hp q hin) (hp p hq)).mp hne
    simp [loss,(hp q hin).dvd_mul,hnd]
  rw [sum_congr rfl he,add_assoc]
  have hd : p ∣ D*p := dvd_mul_left _ _
  simp only [loss,hd,not_true_eq_false,false_and,ite_false,zero_add]
  exact add_le_add le_rfl (by split <;> first | exact le_rfl | positivity)
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {P S : Finset ℕ} {N J r T D : ℕ} {F : ∀ p : ℕ,Finset (ZMod p)}

def lossA (P : Finset ℕ) (J : ℕ) : ℝ := ∑ p∈P,(J:ℝ)/(p:ℝ)^2
def lossB (P : Finset ℕ) (J : ℕ) : ℝ := ∑ p∈P,(J:ℝ)/p

lemma residue_count (S : Finset ℕ) {p : ℕ} (B : Finset (ZMod p)) :
    ∑ x∈S,(if (x:ZMod p)∈B then (1:ℝ) else 0) = ∑ a∈B,((row S a).card:ℝ) := by
  have h (a : ZMod p) : ((row S a).card:ℝ) =
      ∑ x∈S,if (x:ZMod p)=a then (1:ℝ) else 0 := by
    rw [←mul_one ((row S a).card:ℝ),←nsmul_eq_mul,←sum_const,row,sum_filter]
  simp_rw [h]
  rw [sum_comm]
  simp

lemma one_loss {p : ℕ} (hj : (F p).card ≤ J) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : ¬p∣D → ∀ v∈F p, ((row S v).card:ℝ) ≤ a/p+b) :
    (∑ x∈S,loss F D p x) ≤ a*(J/(p:ℝ)^2)+b*(J/(p:ℝ)) := by
  by_cases hn : p∣D
  · simp [loss,hn]
    positivity
  have he (x : ℕ) : loss F D p x = (if (x:ZMod p)∈F p then (1:ℝ) else 0) / p := by
    unfold loss
    simp only [hn,not_false_eq_true,true_and]
    split <;> simp
  simp_rw [he]
  rw [←sum_div,residue_count]
  have hh := sum_le_sum (hs hn)
  rw [sum_const,nsmul_eq_mul] at hh
  refine (div_le_div_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_right
    ((Nat.cast_le (α:=ℝ)).mpr hj) (by positivity))) (Nat.cast_nonneg _)).trans ?_
  exact le_of_eq (by ring)

theorem weight_step (hj : ∀ p∈P,(F p).card ≤ J)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : ∀ x∈S,1 ≤ lack P F D x)
    (hr : ∀ p∈P,¬p∣D → ∀ v∈F p, ((row S v).card:ℝ) ≤ a/p+b) :
    (S.card:ℝ) ≤ a*lossA P J+b*lossB P J := by
  have hh := sum_le_sum hs
  rw [sum_const,nsmul_eq_mul,mul_one] at hh
  unfold lack at hh
  rw [sum_comm] at hh
  refine hh.trans ?_
  rw [lossA,lossB,mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun p hp => one_loss (hj p hp) ha hb (hr p hp)
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {P S : Finset ℕ} {N J r T D : ℕ} {F : ∀ p : ℕ,Finset (ZMod p)}

theorem charged (hp : ∀ p∈P,p.Prime) (ht : ∀ p∈P,T < p) (ht' : 0 < T)
    (hj : ∀ p∈P,(F p).card ≤ J) (hs : S ⊆ range N) (hd : 0 < D) (hd' : through S D)
    (hc : ∀ x∈S,1+(r:ℝ)/T ≤ lack P F D x) :
    (S.card:ℝ) ≤ (N:ℝ)/D * (lossA P J)^r + (lossB P J)^r := by
  induction r generalizing S D with
  | zero => simpa using through_card hs hd hd'
  | succ r ih =>
    have hA : 0 ≤ lossA P J := sum_nonneg fun _ _ => by positivity
    have hB : 0 ≤ lossB P J := sum_nonneg fun _ _ => by positivity
    rw [pow_succ,pow_succ,←mul_assoc]
    refine weight_step hj (by positivity) (by positivity) (fun x hx =>
      (le_add_of_nonneg_right (by positivity)).trans (hc x hx)) ?_
    intro p hh hn v _
    have he (x : ℕ) (hx : x∈row S v) : 1+(r:ℝ)/T ≤ lack P F (D*p) x := by
      have hu := hc x (mem_filter.mp hx).1
      rw [Nat.cast_succ,add_div] at hu
      have hl : 1/(p:ℝ) ≤ 1/(T:ℝ) :=
        one_div_le_one_div_of_le (by exact_mod_cast ht') (by exact_mod_cast (ht p hh).le)
      linarith only [hl,hu,loss_drop hp hh D x F]
    have hi := ih ((filter_subset _ S).trans hs) (Nat.mul_pos hd (hp _ hh).pos)
      (through_row hd' (hp _ hh) hn v) he
    refine hi.trans_eq ?_
    rw [Nat.cast_mul]
    ring

def steep (P : Finset ℕ) (F : ∀ p : ℕ,Finset (ZMod p)) (N : ℕ) :=
  (range N).filter fun x => 2 ≤ lack P F 1 x

theorem rare (hp : ∀ p∈P,p.Prime) (ht : ∀ p∈P,T < p) (ht' : 0 < T)
    (hj : ∀ p∈P,(F p).card ≤ J) (N : ℕ) :
    ((steep P F N).card:ℝ) ≤ N * (lossA P J)^T + (lossB P J)^T := by
  have he (x : ℕ) (hx : x∈steep P F N) : 1+(T:ℝ)/T ≤ lack P F 1 x := by
    rw [div_self (by exact_mod_cast ht'.ne' : (T:ℝ) ≠ 0)]
    exact (show (1:ℝ)+1=2 by norm_num).le.trans (mem_filter.mp hx).2
  simpa only [Nat.cast_one,div_one] using charged hp ht ht' hj
    (show steep P F N ⊆ range N from filter_subset _ _) one_pos (fun _ _ _ _ => one_dvd _) he
end
end Barycenter.TowerMoment
namespace Barycenter.TowerMoment
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {P S : Finset ℕ} {N J r T D : ℕ} {F : ∀ p : ℕ,Finset (ZMod p)}

lemma boundA (ht : ∀ p∈P,T < p) (ht' : 0 < T) (J : ℕ) :
    lossA P J ≤ (J:ℝ)/T := by
  have hn : 0 < (T:ℝ) := by exact_mod_cast ht'
  have hh := square_tail ht' ht
  change (T:ℝ)*(∑ q∈P.attach,1/(q.val:ℝ)^2) ≤ 1 at hh
  rw [sum_attach P (fun p => 1/(p:ℝ)^2)] at hh
  have he : lossA P J = J * ∑ p∈P,1/(p:ℝ)^2 := by
    rw [lossA,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,le_div_iff₀ hn]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg J)]

lemma boundB {Z : ℕ} (hp : ∀ p∈P,p.Prime) (hz : ∀ p∈P,p ≤ Z) (J : ℕ) :
    lossB P J ≤ J*(1+log Z) := by
  have hs : P ⊆ Icc 1 Z := fun p h => mem_Icc.mpr ⟨(hp p h).pos,hz p h⟩
  have hl := harmonic_le_one_add_log Z
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at hl
  simp only [Rat.cast_inv,Rat.cast_natCast] at hl
  have he : lossB P J = J * ∑ p∈P,(p:ℝ)⁻¹ := by
    rw [lossB,mul_sum]
    exact sum_congr rfl fun _ _ => div_eq_mul_inv _ _
  rw [he]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => by positivity)).trans hl) (Nat.cast_nonneg J)

theorem rare_explicit {Z : ℕ} (hp : ∀ p∈P,p.Prime)
    (ht : ∀ p∈P,T < p) (ht' : 0 < T) (hz : ∀ p∈P,p ≤ Z)
    (hj : ∀ p∈P,(F p).card ≤ J) (N : ℕ) :
    ((steep P F N).card:ℝ) ≤ N*((J:ℝ)/T)^T + (J*(1+log Z))^T := by
  refine (rare hp ht ht' hj N).trans ?_
  have hA : 0 ≤ lossA P J := sum_nonneg fun _ _ => by positivity
  have hB : 0 ≤ lossB P J := sum_nonneg fun _ _ => by positivity
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA (boundA ht ht' _) _)
    (Nat.cast_nonneg N)) (pow_le_pow_left₀ hB (boundB hp hz _) _)
end
end Barycenter.TowerMoment
#print axioms Barycenter.TowerMoment.through_row
#print axioms Barycenter.TowerMoment.loss_drop
#print axioms Barycenter.TowerMoment.weight_step
#print axioms Barycenter.TowerMoment.charged
#print axioms Barycenter.TowerMoment.rare
#print axioms Barycenter.TowerMoment.rare_explicit
