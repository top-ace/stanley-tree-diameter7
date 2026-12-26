import D7.PeelProbe

/-!
# Detecting the two half sizes

For a largest half, increasing the variable indexed by its order raises
the edge expression by the all-ones value of the opposite deletion.
In a tie the two increases add. In particular neither can cancel.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

structure Half where
  order : ℕ
  tree : PolyU
  deleted : PolyU

def centreHalf (s : Trunk.Side) : Half :=
  ⟨rootOrder s, withRoot s, withoutRoot s⟩

def pairHalf (s t : Trunk.Side) : Half :=
  ⟨rootOrder s + rootOrder t, withPair s t, withoutRoot s * withRoot t⟩

def tipHalf (p : ℕ) : Half := ⟨1+p, U (childStar p), x₁^p⟩

def firstHalf : Placement → Half
  | .central s _ => centreHalf s
  | .lateral s t _ => pairHalf s t

def secondHalf : Placement → Half
  | .central _ t => centreHalf t
  | .lateral _ _ p => tipHalf p

def upperIndex (e : Placement) := max (firstHalf e).order (secondHalf e).order

structure Readable (a : Half) : Prop where
  big : 1 < a.order
  tree : ∀ k, a.order ≤ k → raised k a.tree = unitU a.tree + if a.order = k then 1 else 0
  deleted : ∀ k, a.order ≤ k → raised k a.deleted = unitU a.deleted
  pos : 0 < unitU a.deleted

lemma centre_readable {s : Trunk.Side} (h : 1 < rootOrder s) : Readable (centreHalf s) where
  big := h
  tree _ hn := raised_table (tree_root s) hn
  deleted _ hn := raised_without s hn
  pos := by
    change 0 < unitU (withoutRoot s)
    rw [unit_without]
    positivity

lemma pair_readable (s t : Trunk.Side) : Readable (pairHalf s t) where
  big := by
    change 1 < rootOrder s + rootOrder t
    have := (tree_root s).pos
    have := (tree_root t).pos
    omega
  tree _ hn := raised_table (tree_graft (tree_root s) (tree_root t)) hn
  deleted k hn := by
    change rootOrder s + rootOrder t ≤ k at hn
    have hs := (tree_root s).pos
    have h₁ : rootOrder s ≤ k := by omega
    have h₂ : rootOrder t < k := by omega
    change raised k (withoutRoot s * U (rootTable t)) = unitU (withoutRoot s * U (rootTable t))
    rw [map_mul,map_mul,raised_without s h₁,raised_table (tree_root t) h₂.le,
      ite_eq_right h₂.ne,add_zero]
  pos := by
    change 0 < unitU (withoutRoot s * U (rootTable t))
    rw [map_mul,unit_without,unit_size (tree_root t)]
    positivity

lemma tip_readable {p : ℕ} (hp : 0 < p) : Readable (tipHalf p) where
  big := by change 1 < 1+p; omega
  tree _ hn := raised_table (tree_child p) hn
  deleted k hn := by
    change 1+p ≤ k at hn
    change raised k (x₁^p) = unitU (x₁^p)
    rw [map_pow,map_pow,raised_x₁ (by omega : 1 < k),unit_x₁]
  pos := by simp [tipHalf]

def shiftU (k : ℕ) (p : PolyU) := raised k p - unitU p

lemma shift_cut {a b : Half} (ha : Readable a) (hb : Readable b)
    {k : ℕ} (ka : a.order ≤ k) (kb : b.order ≤ k) :
    shiftU k (edgeCut a.tree a.deleted b.tree b.deleted) =
      (if a.order=k then unitU b.deleted else 0) +
      (if b.order=k then unitU a.deleted else 0) := by
  simp only [shiftU,edgeCut,map_sub,map_add,map_mul,ha.tree k ka,hb.tree k kb,
    ha.deleted k ka,hb.deleted k kb,raised_x₁ (ha.big.trans_le ka),unit_x₁]
  split_ifs <;> ring

lemma cut_by_halves (e : Placement) :
    coreCut e = edgeCut (firstHalf e).tree (firstHalf e).deleted
      (secondHalf e).tree (secondHalf e).deleted := by
  cases e <;> rfl

lemma shift_upper {e : Placement} (ha : Readable (firstHalf e)) (hb : Readable (secondHalf e)) :
    0 < shiftU (upperIndex e) (coreCut e) := by
  rw [cut_by_halves,upperIndex,shift_cut ha hb (le_max_left _ _) (le_max_right _ _)]
  have p := ha.pos
  have q := hb.pos
  split_ifs <;> omega

lemma shift_above {e : Placement} (ha : Readable (firstHalf e)) (hb : Readable (secondHalf e))
    {k : ℕ} (hk : upperIndex e < k) : shiftU k (coreCut e) = 0 := by
  obtain ⟨ka,kb⟩ := max_lt_iff.mp hk
  rw [cut_by_halves,shift_cut ha hb ka.le kb.le,ite_eq_right ka.ne,ite_eq_right kb.ne,zero_add]

theorem upper_eq {e f : Placement} (ha : Readable (firstHalf e)) (hb : Readable (secondHalf e))
    (hc : Readable (firstHalf f)) (hd : Readable (secondHalf f))
    (eq : coreCut e = coreCut f) : upperIndex e = upperIndex f := by
  rcases lt_trichotomy (upperIndex e) (upperIndex f) with h|h|h
  · have p := shift_upper hc hd
    rw [← eq,shift_above ha hb h] at p
    exact (lt_irrefl _ p).elim
  · exact h
  have p := shift_upper ha hb
  rw [eq,shift_above hc hd h] at p
  exact (lt_irrefl _ p).elim

end D7.Zero
