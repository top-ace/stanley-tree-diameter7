import D7.ZeroPairRegular

/-!
# Reading the difference of the two encoded edge tables

Changing the third denominator from 1 to z^m lowers exactly one
parent degree. Both tables use the same low terminal label. For m
larger than all labels the high endpoints are read without ambiguity.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side} {x z : ℚ} {m : ℕ}

lemma mass_at_zero (z w : ℚ) (m : ℕ) (hs : widths s=0) :
    massOfTypes 0 z m w s = w^degree s := by
  simp [massOfTypes,Multiset.map_const',neighbours_card,hs]

lemma weight_at_zero (hz : 0<z) (hn : z≠1) (hm : 1<m)
    (a : EdgePair s t u v) (d : degree s≠degree t) :
    weightGap 0 z m s t ≠ 0 := by
  have h : z^m≠1 := fun e => (show m≠0 by omega)
    (pow_right_injective₀ hz hn (e.trans (pow_zero _).symm))
  simp only [weightGap,mass_at_zero _ _ _ a.free,mass_at_zero _ _ _ a.other,
    one_pow,zero_mul,add_zero,mul_one,sub_ne_zero]
  exact fun e => d (pow_right_injective₀ (pow_pos hz _) h (mul_right_cancel₀ (pow_pos hz _).ne' e))

theorem separate_gap (hx : 0<x) (hz : 0<z) (hm : 1<m)
    (a : EdgePair s t u v) (o : Oriented s t u v) (d : degree s≠degree t) :
    scoreGap x z m s = scoreGap x z m u := by
  by_cases hn : z=1
  · simp [scoreGap,hn]
  have hy : z^m≠z := fun e => hm.ne' (pow_right_injective₀ hz hn (e.trans (pow_one _).symm))
  apply sub_eq_zero.mp
  exact cancel_on_ray (weight_ray z m s t) ((gap_ray hz m s).sub (gap_ray hz m u))
    (weight_at_zero hz hn hm a d) (fun b hb => score_gap_eq b z m hb hz hn hy a o) x hx

def encodeEdge (m : ℕ) (e : Kind × ℕ) := ends (encodeType m e.1) e.2
def lowerEdge (m : ℕ) (e : Kind × ℕ) := ends (encodeType m e.1-m) e.2
def Packed (m : ℕ) (l : TypedTable) : Prop :=
  ∀ e ∈ l, 0<e.1.1 ∧ e.1.2<m ∧ e.2<m

lemma parent_large {k : Kind} (h : 0<k.1) (m : ℕ) : m ≤ encodeType m k :=
  (Nat.le_mul_of_pos_right m h).trans (Nat.le_add_right _ _)

lemma lower_rate (x : ℚ) (hz : 0<z) {k : Kind} (h : 0<k.1) (m : ℕ) :
    weightRate x z m (z^m) k = chance x z (encodeType m k-m) := by
  have hp : z^encodeType m k = z^m*z^(encodeType m k-m) := by
    rw [←pow_add,Nat.add_sub_of_le (parent_large h m)]
  rw [weightRate,chance,hp,mul_left_comm x,
    show z^m+z^m*(x*z^(encodeType m k-m)) = z^m*(1+x*z^(encodeType m k-m)) by ring]
  exact mul_div_mul_left _ _ (pow_pos hz _).ne'

lemma raised_score (x z : ℚ) (m : ℕ) (l : TypedTable) :
    responseSum x z m 1 l = edgeSum x z (l.map (encodeEdge m)) := by
  simp only [responseSum,edgeSum,Multiset.map_map,Function.comp_def,encodeEdge,ends_score]
  rfl

lemma lowered_score (x : ℚ) (hz : 0<z) {l : TypedTable} (h : Packed m l) :
    responseSum x z m (z^m) l = edgeSum x z (l.map (lowerEdge m)) := by
  rw [edgeSum,Multiset.map_map,responseSum]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro e he
  rw [Function.comp_apply,lowerEdge,ends_score,lower_rate x hz (h _ he).1]

lemma packed_congr {l k : TypedTable} (hl : Packed m l) (hk : Packed m k)
    (h : ∀ x z : ℚ, 0<x → 0<z →
      responseSum x z m (z^m) l - responseSum x z m 1 l =
      responseSum x z m (z^m) k - responseSum x z m 1 k) :
    l.map (encodeEdge m) + k.map (lowerEdge m) =
      k.map (encodeEdge m) + l.map (lowerEdge m) := by
  have good (a b : TypedTable) : ordered (a.map (encodeEdge m) + b.map (lowerEdge m)) := by
    intro p hp
    rcases Multiset.mem_add.mp hp with he|he
    · obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp he
      exact ends_le _ _
    obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp he
    exact ends_le _ _
  apply edgeSum_injective (good _ _) (good _ _)
  intro x z hx hz
  have e := h x z hx hz
  rw [lowered_score _ hz hl,lowered_score _ hz hk,raised_score,raised_score] at e
  rw [edgeSum_add,edgeSum_add]
  linear_combination -e

end D7.Zero
