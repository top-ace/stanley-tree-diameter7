import D7.PeelOrders

/-!
# Deciding which zero edge occurs

For two zero centres both deleted forests contain an edge. Their
all-ones values exceed one. For a lateral edge the deletion at the
child consists of isolated terminals only, so its value is one.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

lemma central_response {s t : Trunk.Side} (hs : Alive s) (ht : Alive t)
    (hm : widths s = 0) (hn : widths t = 0) :
    1 < shiftU (upperIndex (.central s t)) (coreCut (.central s t)) := by
  have a := central_long hs hm
  have b := central_long ht hn
  have ra := centre_readable (s:=s) (by omega)
  have rb := centre_readable (s:=t) (by omega)
  have da : 1 < unitU (centreHalf s).deleted := many_deletions hs hm
  have db : 1 < unitU (centreHalf t).deleted := many_deletions ht hn
  change 1 < shiftU (max (centreHalf s).order (centreHalf t).order)
    (edgeCut (centreHalf s).tree (centreHalf s).deleted (centreHalf t).tree (centreHalf t).deleted)
  rw [shift_cut ra rb (le_max_left _ _) (le_max_right _ _)]
  split_ifs <;> omega

lemma lateral_response (s t : Trunk.Side) {p : ℕ} (hp : 0 < p)
    (h : 1+p < upperIndex (.lateral s t p)) :
    shiftU (upperIndex (.lateral s t p)) (coreCut (.lateral s t p)) = 1 := by
  change (tipHalf p).order < max (pairHalf s t).order (tipHalf p).order at h
  have hl : (tipHalf p).order < (pairHalf s t).order := by omega
  change shiftU (max (pairHalf s t).order (tipHalf p).order)
    (edgeCut (pairHalf s t).tree (pairHalf s t).deleted (tipHalf p).tree (tipHalf p).deleted) = 1
  rw [max_eq_left hl.le, shift_cut (pair_readable s t) (tip_readable hp) le_rfl hl.le,
    ite_eq_left rfl,ite_eq_right hl.ne, add_zero]
  simp [tipHalf]

lemma cross_impossible {s t u v : Trunk.Side} {p : ℕ} (hs : Alive s) (ht : Alive t)
    (hm : widths s = 0) (hn : widths t = 0) (hp : 0 < p)
    (ends : endpoints (.central s t) = endpoints (.lateral u v p))
    (eq : coreCut (.central s t) = coreCut (.lateral u v p)) : False := by
  have a := central_long hs hm
  have b := central_long ht hn
  have hi := upper_eq (e:=.central s t) (f:=.lateral u v p)
    (centre_readable (by omega)) (centre_readable (by omega))
    (pair_readable _ _) (tip_readable hp) eq
  have mem : p ∈ endpoints (.central s t) := by rw [ends]; simp [endpoints]
  simp [endpoints] at mem
  have hl : 1+p < upperIndex (.lateral u v p) := by
    rw [← hi]
    change 1+p < max (rootOrder s) (rootOrder t)
    omega
  have h := central_response hs ht hm hn
  rw [hi,eq,lateral_response u v hp hl] at h
  exact (lt_irrefl _ h)

lemma positive_empty_iff (s : Trunk.Side) : terminalCount s = 0 ↔ positive s = 0 := by
  constructor
  · intro h
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨hb,ne⟩ := Multiset.mem_filter.mp hb
    obtain ⟨hs,hk⟩ := Multiset.mem_filter.mp hb
    have hp : Trunk.star (row b).card ∈ posStars s := Multiset.mem_map.mpr
      ⟨b,Multiset.mem_filter.mpr ⟨hs,ne⟩,rfl⟩
    have hi : (row b).card ∈ (posStars s).map Multiset.card := Multiset.mem_map.mpr
      ⟨_,hp,by simp [Trunk.star]⟩
    exact hk (Multiset.card_eq_zero.mp (Multiset.sum_eq_zero_iff.mp h _ hi))
  intro h
  apply Multiset.sum_eq_zero_iff.mpr
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hz
  obtain ⟨hb,hl⟩ := Multiset.mem_filter.mp hb
  have h0 : row b = 0 := by
    by_contra ne
    have k : tag b ∈ positive s := Multiset.mem_map.mpr
      ⟨b,Multiset.mem_filter.mpr ⟨Multiset.mem_filter.mpr ⟨hb,ne⟩,hl⟩,rfl⟩
    rw [h] at k
    exact Multiset.notMem_zero _ k
  simp [Trunk.star,h0]

lemma no_posStars {s : Trunk.Side} (h : (posStars s).card = 0) :
    positive s = 0 ∧ direct s = 0 := by
  have none : ∀ b ∈ s, label b = 0 := by
    intro b hb
    by_contra ne
    have k : Trunk.star (row b).card ∈ posStars s := Multiset.mem_map.mpr
      ⟨b,Multiset.mem_filter.mpr ⟨hb,ne⟩,rfl⟩
    rw [Multiset.card_eq_zero.mp h] at k
    exact Multiset.notMem_zero _ k
  constructor
  · rw [← positive_empty_iff]
    simp [terminalCount,Multiset.card_eq_zero.mp h]
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨hb,hr⟩ := Multiset.mem_filter.mp hb
  obtain ⟨hb,hne⟩ := Multiset.mem_filter.mp hb
  apply hne
  rw [simple_eq hr,none b hb,Multiset.replicate_zero]

/-- The exceptional configuration has zero isolates present, no
positive child and no terminal directly adjacent to the positive centre. -/
def exceptional : Placement → Prop
  | .central _ _ => False
  | .lateral s t _ => widths t ≠ 0 ∧ positive s = 0 ∧ positive t = 0 ∧ direct t = 0

lemma surplus_zero {s t : Trunk.Side} (p : ℕ) (ht : Alive t) (hs : surplus s t = 0) :
    exceptional (.lateral s t p) := by
  unfold surplus at hs
  obtain ⟨h,d⟩ := no_posStars (s:=t) (by omega)
  refine ⟨?_,(positive_empty_iff s).mp (by omega),h,d⟩
  intro he
  have := terminal_present ht he
  omega

def central : Placement → Prop
  | .central _ _ => True
  | .lateral _ _ _ => False

def firstWeight : Placement → ℕ
  | .central s _ => degree s
  | .lateral s _ _ => degree s

def supported : Placement → Prop
  | .central s t => Alive s ∧ Alive t ∧ widths s = 0 ∧ widths t = 0
  | .lateral s t p => Alive t ∧ widths s = {p} ∧ 0 < p

lemma placement_supported {s t : Trunk.Side} {e : Placement}
    (hs : Alive s) (ht : Alive t) (h : OneZeroEdge s t e) : supported e := by
  have pos {u : Trunk.Side} {p : ℕ} (hm : widths u = {p}) : 0 < p :=
    widths_positive u p (by simp [hm])
  cases h with
  | central _ _ hm hn => exact ⟨hs,ht,hm,hn⟩
  | left _ hm _ => exact ⟨ht,hm,pos hm⟩
  | right _ hm _ => exact ⟨hs,hm,pos hm⟩

lemma lateral_orient {s t u v : Trunk.Side} {p q : ℕ}
    (a : supported (.lateral s t p)) (b : supported (.lateral u v q))
    (ends : endpoints (.lateral s t p) = endpoints (.lateral u v q))
    (sizes : (rootOrder s + rootOrder t = rootOrder u + rootOrder v ∧ 1+p = 1+q) ∨
      (rootOrder s + rootOrder t = 1+q ∧ 1+p = rootOrder u + rootOrder v)) :
    degree s = degree u ∨ (exceptional (.lateral s t p) ∧ exceptional (.lateral u v q)) := by
  obtain ⟨ht,hm,_⟩ := a
  obtain ⟨hv,hn,_⟩ := b
  have sum : degree s + p = degree u + q := by
    simpa [endpoints] using congrArg Multiset.sum ends
  have mem : degree s ∈ endpoints (.lateral u v q) := by rw [← ends]; simp [endpoints]
  simp [endpoints] at mem
  rw [lateral_order (t:=t) hm,lateral_order (t:=v) hn] at sizes
  by_cases eq : degree s = degree u
  · exact .inl eq
  exact .inr ⟨surplus_zero p ht (by omega),surplus_zero q hv (by omega)⟩

/-- The edge polynomial distinguishes the two placements even when
all four endpoint labels being compared are allowed to repeat. -/
theorem edge_orient {s t u v : Trunk.Side} {e f : Placement} (m : Trunk.Match s t u v)
    (h : OneZeroEdge s t e) (h' : OneZeroEdge u v f)
    (ends : endpoints e = endpoints f) (hr : (isolates e).sum = (isolates f).sum) :
    (central e ↔ central f) ∧
    (¬central e → firstWeight e = firstWeight f ∨ (exceptional e ∧ exceptional f)) := by
  have a := placement_supported m.left m.right h
  have b := placement_supported m.left' m.right' h'
  have eq := edge_recover m h h' hr
  have sizes := half_orders m h h' hr
  cases e with
  | central s t =>
    cases f with
    | central u v => simp [central]
    | lateral u v p =>
      obtain ⟨hs,ht,hm,hn⟩ := a
      exact (cross_impossible hs ht hm hn b.2.2 ends eq).elim
  | lateral s t p =>
    cases f with
    | central u v =>
      obtain ⟨hu,hv,hm,hn⟩ := b
      exact (cross_impossible hu hv hm hn a.2.2 ends.symm eq.symm).elim
    | lateral u v q =>
      exact ⟨Iff.rfl, fun _ => lateral_orient a b ends sizes⟩

end D7.Zero
