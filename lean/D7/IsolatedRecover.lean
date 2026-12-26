import D7.CoreDelta

/-!
# Isolated-centre reconstruction

The scalar branch product tests the whole selection table. At a fixed
positive order the response of the isolated side has one fewer power
of w. After the total table is fixed this response must vanish. One
fixed appended label detects any nonzero remaining side difference.
-/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Deck Symbol Machine

lemma total_mark {j : ℕ} (hj : 0<j) {U : Bag} (h : Pole.Layer j U) :
    Head (Hub.psi model.y (FD.total U (marked model))) j (FD.total U (R 1)) := by
  rw [FD.total,map_multiset_sum,Multiset.map_map]
  apply head_sum
  intro a ha
  obtain ⟨hp,_,e⟩ := h a ha
  have k := Symbol.zero_head a.1 hp
    (Multiset.card_pos.mp (show 0<a.2.card by omega))
  rw [e] at k
  exact k

lemma change_head (s u : Side) {j : ℕ} (hj : 0<j) :
    Head (Hub.psi model.y (change j s u)) j
      (FD.delta (slice j (bright s)) (slice j (bright u)) (R 1)) := by
  rw [change,FD.delta,map_sub]
  exact (total_mark hj (Pole.slice_layer (allowed s) j)).sub
    (total_mark hj (Pole.slice_layer (allowed u) j))

variable {s t u v : Side} {j : ℕ}

lemma degree_gap {a p q r : Poly} (i : ℕ)
    (low : q.natDegree ≤ i) (close : a*p+q*r=0) {d : ℕ} {b : Pole.Laurent}
    (ne : b≠0) (h : Head p (d+1) b) (le : r.natDegree≤d) : a.coeff i=0 := by
  by_contra bad
  have m : i≤a.natDegree := le_natDegree_of_ne_zero bad
  have n : p.natDegree=d+1 := le_antisymm h.1
    (le_natDegree_of_ne_zero (h.2.trans_ne ne))
  have z := congrArg natDegree (eq_neg_of_add_eq_zero_left close)
  have x : a≠0 := by intro he;rw [he,coeff_zero] at bad;exact bad rfl
  have y : p≠0 := by intro he;rw [he,natDegree_zero] at n;omega
  rw [natDegree_mul x y,natDegree_neg,n] at z
  have bound := (natDegree_mul_le (p:=q) (q:=r)).trans (Nat.add_le_add low le)
  omega

lemma below_more {A B : Bag} (h : Deck.Below j A B) (e : slice j A=slice j B) :
    Deck.Below (j+1) A B := by
  intro k hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with l|rfl
  · exact h k l
  exact e

lemma isolated_step (m : Match s t u v) (a : Fixed s u) (b : Fixed t v)
    (h : Isolated s) (r : Ready t) (data : Good (all s t) (all u v)) (hj : 0<j)
    (e : Below j (bright s) (bright u)) (f : Below j (bright t) (bright v)) :
    slice j (bright s)=slice j (bright u) ∧ slice j (bright t)=slice j (bright v) := by
  have rel := first_isolated m a b h e f
  have p := change_head s u hj
  obtain ⟨d,z,ne,left,right⟩ := gain_head (isolated_many h m.left) r
  have disappear := degree_gap j p.1 rel ne left right
  have total : slice j (all s t)=slice j (all u v) := by
    by_contra bad
    exact (first_nonzero (allowed_add (allowed s) (allowed t))
      (allowed_add (allowed u) (allowed v)) data ⟨below_add e f,bad⟩).2 disappear
  have zero : PowerSeries.coeff j (freePart s t-freePart u v)=0 :=
    PowerSeries.X_pow_dvd_iff.mp (free_change (below_more (below_add e f) total)).low j (by omega)
  rw [zero,zero_mul,zero_add] at rel
  have q := (mul_eq_zero.mp rel).resolve_right (G_ne r)
  have g : slice j (bright s)=slice j (bright u) := by
    by_contra bad
    have ht := p.2
    rw [q,coeff_zero] at ht
    exact selected_ne (allowed s) (allowed u) ⟨e,bad⟩ hj (by decide : 0<1) ht.symm
  rw [all,all,Deck.plus,Deck.plus,g] at total
  exact ⟨g,add_left_cancel total⟩

theorem isolated (m : Match s t u v) (a : Fixed s u) (b : Fixed t v)
    (h : Isolated s) (r : Ready t) (data : Good (all s t) (all u v))
    (es : (bright s).map childType=(bright u).map childType)
    (et : (bright t).map childType=(bright v).map childType) :
    bright s=bright u ∧ bright t=bright v := by
  have start {A B : Bag} (q : A.map childType=B.map childType) : slice 0 A=slice 0 B := by
    have e := congrArg (Multiset.map (fun t : Kind => (t.2,(0:Row)))) q
    rw [Multiset.map_map,Multiset.map_map] at e
    rw [slice_zero,slice_zero]
    exact e
  have every (k : ℕ) :
      slice k (bright s)=slice k (bright u) ∧ slice k (bright t)=slice k (bright v) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases z : k=0
      · subst k
        exact ⟨start es,start et⟩
      exact isolated_step m a b h r data (Nat.pos_of_ne_zero z)
        (fun j hj => (ih j hj).1) (fun j hj => (ih j hj).2)
  exact ⟨Deck.injective (fun k => (every k).1),Deck.injective (fun k => (every k).2)⟩

end D7.Seat
