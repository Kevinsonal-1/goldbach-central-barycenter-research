import ExactFlowBase
namespace Barycenter.ExactFlow
open Finset Real Filter Spectrum BaryAverage Shadow P2Rows
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 4096
variable {t X m n p q i j k e a b c d v : ℕ} {σ τ : Bits} {M : Mask}


def offered (t i A : ℕ) : Finset ℕ := (band (2*i) A 4 (4*t/64)).image Prod.fst
def onward (t i A : ℕ) := offered t i A \ misses (4*(2*t)) (2*i)

variable {A : ℕ}
lemma offered_card (t i A : ℕ) :
    (offered t i A).card = (band (2*i) A 4 (4*t/64)).card := by
  apply card_image_of_injOn
  rintro ⟨x,y⟩ h ⟨u,v⟩ h' he
  have hx := (mem_filter.mp (mem_filter.mp h).1).2.2.2
  have hu := (mem_filter.mp (mem_filter.mp h').1).2.2.2
  dsimp only at he hx hu
  exact Prod.ext he (show y=v by omega)

lemma onward_fact (h : q∈onward t i A) :
    q∈live (2*t) i ∧ Pair (2*i) q ∧ Mid (2*i) q ∧
    ∃ r, Pair (2*i) r ∧ q≠r ∧ q+r=2*A ∧
      4≤Nat.dist A r ∧ Nat.dist A r<4+4*t/64 := by
  obtain ⟨hq,hn⟩ := mem_sdiff.mp h
  obtain ⟨⟨x,r⟩,hh,he⟩ := mem_image.mp hq
  dsimp only at he
  subst x
  obtain ⟨h₀,h₁⟩ := mem_filter.mp hh
  obtain ⟨ha,hne,hm,hx⟩ := mem_filter.mp h₀
  obtain ⟨h₂,h₃⟩ := mem_product.mp ha
  exact ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨h₂,hm⟩,hn⟩,label_mem.mp h₂,hm,
    r,label_mem.mp h₃,hne,hx,h₁⟩

def threshold (t : ℕ) :=
  32 ≤ t ∧ 81920 ≤ exp (-40)*log ↑(4*t:ℕ)
lemma eventually_threshold : ∀ᶠ t : ℕ in atTop, threshold t := by
  filter_upwards [eventually_ge_atTop (32:ℕ),P2Rows.log_event (81920/exp (-40))]
    with t ht h
  have hh : log t ≤ log ↑(4*t:ℕ) :=
    log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show t≤4*t by omega))
  refine ⟨ht,?_⟩
  rw [mul_comm,← div_le_iff₀ (exp_pos _)]
  exact h.trans hh

lemma reserve (ht : threshold t) (hi : i<10*t) (hf : full (2*t) i) :
    4096*((misses (4*(2*t)) (2*i)).card:ℝ)*(log ↑(4*t:ℕ))^4 ≤ exp (-40)*t := by
  have hh := hf.1
  obtain ⟨ht,hl⟩ := ht
  have hx : 0 < log ↑(4*t:ℕ) := log_pos (by exact_mod_cast (show 1<4*t by omega))
  have hm : log ↑(4*t:ℕ) ≤ log ↑(4*(2*t):ℕ) :=
    log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show 4*t≤4*(2*t) by omega))
  have hn : ((BaryAverage.parents (2*i)).card:ℝ) ≤ 20*t := by
    exact_mod_cast (show (BaryAverage.parents (2*i)).card ≤ 20*t from
      (card_filter_le _ _).trans ((card_filter_le _ _).trans (by rw [card_range];omega)))
  have hb := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hm 5)
    (Nat.cast_nonneg _)).trans (hh.trans hn)
  apply le_of_mul_le_mul_right _ hx
  linarith only [hb,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) t)]

def many (t i A : ℕ) :=
  exp (-40)*t < 4096*((onward t i A).card:ℝ)*(log ↑(4*t:ℕ))^4

lemma many_of_plenty (ht : threshold t) (hi : i<10*t) (hf : full (2*t) i)
    (hh : plenty (4*t/64) (2*log ↑(4*t:ℕ)) (band (2*i) A 4 (4*t/64)).card) :
    many t i A := by
  have hu := reserve ht hi hf
  have hz := ht.1
  have hn : (t:ℝ) ≤ 32*((4*t/64:ℕ):ℝ) := by
    exact_mod_cast (show t≤32*(4*t/64) by omega)
  unfold plenty at hh
  rw [← offered_card] at hh
  have hd : ((offered t i A).card:ℝ) ≤
      (onward t i A).card+((misses (4*(2*t)) (2*i)).card:ℝ) := by
    exact_mod_cast card_le_card_sdiff_add_card (s:=offered t i A) (t:=misses (4*(2*t)) (2*i))
  unfold many
  linarith only [hu,hh,mul_le_mul_of_nonneg_left hn (exp_pos (-40)).le,
    mul_le_mul_of_nonneg_right hd (pow_nonneg (log_natCast_nonneg (4*t)) 4)]

#print axioms onward_fact
#print axioms many_of_plenty
end
end Barycenter.ExactFlow
