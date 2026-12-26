import D7.RowRecReflect

/-!
# Equal constant profiles

For width one or two the recovered pooled moment suffices. At larger
width only the pooled deleted-constant records of that width are used.
The centre calculation distinguishes the two possible assignments
unless the formal factors coincide, in which case both assignments
give the same pooled multiset of rows.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open Circle (Flat flat_card width_of fixed_rest own_group)
open Trunk (zeroRows)

attribute [local instance] laurent_char

variable {A B U V : Side} {m p : ℕ}

lemma flat_agree (ha : Flat A m p) (hb : Flat B m p) (hu : Flat U m p) (hv : Flat V m p)
    (hm : 2≤m) (hp : 0<p) (eq : G labels A=G labels U ∧ G labels B=G labels V)
    (h : G labels A=G labels B) (hn : (A+B).map N=(U+V).map N) : A+B=U+V := by
  rcases Circle.aligned_flat ha hb hu hv hm hp eq hn with ⟨l,r⟩|⟨l,r,_⟩
  · rw [l,r]
  have l' := h.trans eq.2
  have r' := h.symm.trans eq.1
  have f := fixed_rest ha hv (by omega) hp l' l
    (Lock.sum_of_G ((flat_card ha).trans (flat_card hv).symm) (hm.trans_eq (flat_card ha).symm) l')
  have g := fixed_rest hb hu (by omega) hp r' r
    (Lock.sum_of_G ((flat_card hb).trans (flat_card hu).symm) (hm.trans_eq (flat_card hb).symm) r')
  rw [f,g,add_comm]

lemma cover_four (A B U V : Side) :
    ∃ S, Covers A S ∧ Covers B S ∧ Covers U S ∧ Covers V S := by
  refine ⟨(A.sum.toFinset ∪ B.sum.toFinset) ∪ (U.sum.toFinset ∪ V.sum.toFinset),
    (cover_self A).enlarge ?_,(cover_self B).enlarge ?_,
    (cover_self U).enlarge ?_,(cover_self V).enlarge ?_⟩
  all_goals intro i hi; simp [hi]

variable {s t u v : Trunk.Side}

lemma CentralData.flip (e : CentralData s t u v) : CentralData s t v u := by
  refine ⟨Zero.exchange_right e.matchTrees,e.left,e.right,e.fourth,e.third,?_⟩
  rw [brightPair,brightPair,add_comm (Deck.bright v)]
  exact e.initial

lemma CentralData.flat_aligned (e : CentralData s t u v)
    (ha : Flat (zeroRows s) m p) (hb : Flat (zeroRows t) m p)
    (hu : Flat (zeroRows u) m p) (hv : Flat (zeroRows v) m p)
    (hm : 2≤m) (hp : 0<p)
    (eq : G labels (zeroRows s)=G labels (zeroRows u) ∧
      G labels (zeroRows t)=G labels (zeroRows v))
    (high : 3≤p → (zeroRows s+zeroRows t).map N=(zeroRows u+zeroRows v).map N) :
    zeroRows s+zeroRows t=zeroRows u+zeroRows v := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm] at hn
  subst m
  obtain ⟨S,a,b,c,d⟩ := cover_four (zeroRows s) (zeroRows t) (zeroRows u) (zeroRows v)
  have sa : rowsOf p (zeroRows s) := fun _ h => width_of ha h
  have sb : rowsOf p (zeroRows t) := fun _ h => width_of hb h
  have su : rowsOf p (zeroRows u) := fun _ h => width_of hu h
  have sv : rowsOf p (zeroRows v) := fun _ h => width_of hv h
  have ca := flat_card ha
  have cb := flat_card hb
  have cu := flat_card hu
  have cv := flat_card hv
  have bal := matrix_balance laurentPoint.up X sa sb su sv a b c d ca cb cu cv eq
    (e.residue laurentPoint.up X)
  have h := pooled_top sa sb hp a b c d ca cb bal
  by_cases small : p<3
  · have l := G_lower (ca.trans cu.symm) eq.1
    have r := G_lower (cb.trans cv.symm) eq.2
    rw [ca] at l
    rw [cb] at r
    have full := h.extend (a.add b) (c.add d) (sa.add sb) (su.add sv)
      ((valid_rows s).add (valid_rows t)) ((valid_rows u).add (valid_rows v))
      (by rw [Multiset.card_add,Multiset.card_add,ca,cb,cu,cv]) (l.add r)
    rcases (show p=1 ∨ p=2 by omega) with rfl|rfl
    · exact full.singles (by omega) (sa.add sb) (su.add sv)
    exact full.pairs (by omega) (sa.add sb) (su.add sv)
  rcases split_balance sa sb su sv a b c d (valid_rows s) (valid_rows t) (valid_rows u)
    (valid_rows v) ca cb cu cv eq h bal with ⟨l,r⟩|same
  · rw [l,r]
  exact flat_agree ha hb hu hv hm hp eq
    (readout_recovers sa sb (valid_rows s) (valid_rows t) hp same) (high (le_of_not_gt small))

theorem CentralData.flat_equal (e : CentralData s t u v)
    (ha : Flat (zeroRows s) m p) (hb : Flat (zeroRows t) m p)
    (hu : Flat (zeroRows u) m p) (hv : Flat (zeroRows v) m p)
    (hm : 2≤m) (hp : 0<p)
    (high : 3≤p → (zeroRows s+zeroRows t).map N=(zeroRows u+zeroRows v).map N) :
    zeroRows s+zeroRows t=zeroRows u+zeroRows v := by
  have prod := Hub.bare_product labels e.matchTrees e.left e.right e.third e.fourth
  rcases Circle.same_factors ha hu hv hm hp prod with left|right
  · exact e.flat_aligned ha hb hu hv hm hp left high
  rw [add_comm (zeroRows u)]
  exact e.flip.flat_aligned ha hb hv hu hm hp right (by rw [add_comm (zeroRows v)]; exact high)

theorem CentralData.flat_weak (e : CentralData s t u v)
    (ha : Flat (zeroRows s) m p) (hb : Flat (zeroRows t) m p)
    (hu : Flat (zeroRows u) m p) (hv : Flat (zeroRows v) m p)
    (hm : 2≤m) (hp : 0<p)
    (weak : Weak (zeroRows s+zeroRows t) (zeroRows u+zeroRows v)) :
    zeroRows s+zeroRows t=zeroRows u+zeroRows v := by
  apply e.flat_equal ha hb hu hv hm hp
  intro high
  have h := weak.high p high
  rwa [group_add,group_add,own_group ha,own_group hb,own_group hu,own_group hv] at h

end D7.RowRec
