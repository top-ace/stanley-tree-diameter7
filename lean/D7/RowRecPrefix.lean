import D7.RowRecShort

/-!
# Initial positions for unequal profiles

Use only the common monic records at sizes at least three and the
single reciprocal square sum at size two. Vanishing on the restricted
directions is propagated by the Vandermonde equations. The extension
from initial positions to all occupied positions requires rank one.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

structure Weak (W U : Side) : Prop where
  high : ∀ p, 3≤p → (group W p).map N=(group U p).map N
  two : rowMoment (group W 2) reciprocal 2=rowMoment (group U 2) reciprocal 2

def initial (S : Finset ℕ) (d p : ℕ) := (S.filter fun q => q<p).card ≤ d

lemma tests_mono {p q : ℕ} (le : p≤q) : tests p≤tests q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact test_power (i.isLt.trans_le le)

lemma group_add (W U : Side) (p : ℕ) : group (W+U) p=group W p+group U p := by
  simp [group]

lemma group_same {W U : Side} (same : profile W=profile U) (p : ℕ) :
    (group W p).card=(group U p).card := by rw [group_card,group_card,same]

lemma entry_expr (W U : Side) (p h : ℕ) (z : Vector) :
    differences W U h z p =
      scalar h*(rowMoment (group W p) z h-rowMoment (group U p) z h) := rfl

lemma group_below {W U : Side} {h : ℕ} (low : ∀ z, earlier z W U h) (p : ℕ) :
    Below (group W p) (group U p) h :=
  fun z i hi lt => sub_eq_zero.mp (low z i hi lt p)

lemma group_identified {W U : Side} {p h : ℕ} (same : profile W=profile U)
    (low : ∀ z, earlier z W U h) (pos : 0<h)
    (bound : (profile W).count p≤h) (off : p∉moving (profile W) (differences W U h)) :
    group W p=group U p := by
  apply Below.recover (h:=h+1) _ (group_same same p) (by rw [group_card]; omega)
  intro z i hi lt
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with hl|rfl
  · exact group_below low p z i hi hl
  · by_contra hn
    have he : differences W U i z p≠0 :=
      mul_ne_zero (scalar_ne pos) (sub_ne_zero.mpr hn)
    have cost : i≤(profile W).count p := le_of_not_gt (fun h => he (entries_support same (low z) p h))
    exact off (moving_mem.mpr ⟨Multiset.count_pos.mp (pos.trans_le cost),z,he⟩)

lemma group_off {W U : Side} {p h : ℕ} (eq : group W p=group U p) :
    p∉moving (profile W) (differences W U h) := by
  intro hp
  obtain ⟨_,z,ne⟩ := moving_mem.mp hp
  exact ne (by rw [entry_expr,eq,sub_self,mul_zero])

lemma group_strict {W U : Side} {p h : ℕ} (same : profile W=profile U)
    (low : ∀ z, earlier z W U h) (pos : 0<p) (hh : 2≤h)
    (onSize : p∈moving (profile W) (differences W U h))
    (restricted : ∀ z∈tests p, differences W U h z p=0) :
    h<(profile W).count p := by
  have le := moving_cost (fun z => entries_support same (low z)) onSize
  by_contra! small
  apply group_off (h:=h) _ onSize
  apply test_exclusion (group_rows W p) (group_rows U p) (group_same same p)
    ((group_card W p).trans (le_antisymm small le)) pos hh (group_below low p)
  intro z hz
  have he := restricted z hz
  rw [entry_expr] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (scalar_ne (by omega)))

variable {L M : Multiset ℕ} {F G : Directions} {h p : ℕ}

lemma Family.initial_value (e : Family L M h F G) {z : Vector}
    (small : initial (moving (L+M) (F+G)) (L.card-h) p)
    (large : ∀ q ∈ moving (L+M) (F+G), p≤q → (F+G) z q=0) : F z=0 ∧ G z=0 := by
  apply Relation.separate e.sizes (e.valid z)
  funext q
  by_contra hn
  let K := L+M
  have hc : h≤K.count q := le_of_not_gt (fun lt => hn ((e.valid z).support q lt))
  have hm := Multiset.count_pos.mp (e.sizes.pos.trans_le hc)
  have low := support_lower (f:=F z+G z) ⟨q,hm,hn⟩ (Relation.moments e.sizes (e.valid z))
  have sub : active K (F z+G z) ⊆ (moving K (F+G)).filter (fun r => r<p) := by
    intro r hr
    obtain ⟨hs,ne⟩ := active_mem.mp hr
    have mem : r∈moving K (F+G) := moving_mem.mpr ⟨hs,z,ne⟩
    exact Finset.mem_filter.mpr ⟨mem,lt_of_not_ge (fun le => ne (large r mem le))⟩
  exact Nat.not_succ_le_self _ (low.trans ((Finset.card_le_card sub).trans small))

variable {A B U V : Side}

lemma ChangeOrder.total_low (o : ChangeOrder A B U V h) (q : ℕ) :
    Below (group (A+B) q) (group (U+V) q) h := by
  intro z i hi lt
  rw [group_add,group_add,rowMoment_add,rowMoment_add,group_below o.lowA q z i hi lt,
    group_below o.lowB q z i hi lt]

lemma DifferentData.restriction (e : DifferentData A B U V) (o : ChangeOrder A B U V h)
    (data : Weak (A+B) (U+V)) (q : ℕ) (hq : 0<q) {z : Vector} (hz : z∈tests q) :
    (differences A U h+differences B V h) z q=0 := by
  have ht : profile (A+B)=profile (U+V) := by rw [profile_add,profile_add,e.left,e.right]
  have he := weak_restriction o.lower hq (group_rows (A+B) q) (group_rows (U+V) q)
    (group_same ht q) (o.total_low q) (data.high q) (by rintro rfl; exact data.two) z hz
  rw [group_add,group_add,rowMoment_add,rowMoment_add] at he
  rw [Pi.add_apply,Pi.add_apply,entry_expr,entry_expr]
  linear_combination scalar h*he

theorem DifferentData.prefix (e : DifferentData A B U V) (o : ChangeOrder A B U V h)
    (data : Weak (A+B) (U+V)) (p : ℕ)
    (onSize : p∈moving (profile A+profile B) (differences A U h+differences B V h))
    (whereAt : initial (moving (profile A+profile B) (differences A U h+differences B V h))
      (A.card-h) p ∨ rho (differences A U h) (differences B V h)=1) :
    (p∈moving (profile A) (differences A U h) → h<(group A p).card) ∧
    (p∈moving (profile B) (differences B V h) → h<(group B p).card) := by
  have pos : 0<p := (Multiset.mem_add.mp (moving_mem.mp onSize).1).elim
    (e.positiveA p) (e.positiveB p)
  have hz (z : Vector) (ht : z∈tests p) : differences A U h z=0 ∧ differences B V h z=0 := by
    rcases whereAt with early|one
    · apply (e.family o).initial_value (p:=p) (by rwa [profile_card])
      exact fun q _ le => e.restriction o data q (pos.trans_le le) (tests_mono le ht)
    · exact (e.family o).rank_one_at one onSize (e.restriction o data p pos ht)
  rw [group_card,group_card]
  exact ⟨fun ha => group_strict e.left o.lowA pos o.lower ha
      (fun z ht => congrFun (hz z ht).1 p),
    fun hb => group_strict e.right o.lowB pos o.lower hb
      (fun z ht => congrFun (hz z ht).2 p)⟩

end D7.RowRec
