import D7.RowRecTriRank

/-!
# The two triple allowances

At order two, a triple is a single group of three after removing an
opposite group of length at most two. Among initial positions all but
the last of these vanish on the enlarged reciprocal test space.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

def tripleAt (A B : Side) (p : ℕ) : Prop :=
  ((profile A).count p=3 ∧ (profile B).count p≤2) ∨
    ((profile B).count p=3 ∧ (profile A).count p≤2)

def visibleAt (H : Directions) (p : ℕ) : Prop := ∃ z∈tests (p+1), H z p≠0

lemma isolated_half {A B U V : Side} {p : ℕ} (hp : 0<p)
    (data : Weak (A+B) (U+V)) (agg : (group A p).sum=(group U p).sum)
    (off : group B p=group V p) (count : (profile A).count p=3)
    (mem : p∈totalSizes A B U V 2)
    (hidden : ¬visibleAt (differences A U 2+differences B V 2) p) :
    halfTest (differences A U 2+differences B V 2) p := by
  have eq (z : Vector) : (differences A U 2+differences B V 2) z p =
      scalar 2*quadraticChange (group A p) (group U p) z := by
    rw [Pi.add_apply,Pi.add_apply,entry_expr,entry_expr,off,sub_self,mul_zero,add_zero]; rfl
  have hc := (group_card A p).trans count
  have ne : group A p≠group U p := by
    intro he
    obtain ⟨_,z,hn⟩ := moving_mem.mp mem
    exact hn (by rw [eq,he,quadraticChange,sub_self,mul_zero])
  have sa := group_rows A p
  have su := group_rows U p
  apply convert_half (scalar_ne (by decide : 0<2)) eq
  rcases (show p=1 ∨ p=2 ∨ 3≤p by omega) with rfl|rfl|ge
  · exact False.elim (ne ((first_aggregate agg).singles le_rfl sa su))
  · exact weak_three_pairs sa su hc agg ne
  · apply three_rows hp sa su (data.residual off ge) hc agg ne
    intro v hv
    by_contra hn
    exact hidden ⟨v,hv,by rw [eq]; exact mul_ne_zero (scalar_ne (by decide)) hn⟩

variable {A B U V : Side} {p : ℕ}

lemma DifferentData.triple_half (e : DifferentData A B U V) (o : ChangeOrder A B U V 2)
    (data : Weak (A+B) (U+V)) (mem : p∈totalSizes A B U V 2)
    (whereAt : initial (totalSizes A B U V 2) (A.card-2) p ∨
      rho (differences A U 2) (differences B V 2)=1)
    (tri : tripleAt A B p) (hidden : ¬visibleAt (differences A U 2+differences B V 2) p) :
    halfTest (differences A U 2+differences B V 2) p := by
  have pos : 0<p := (Multiset.mem_add.mp (moving_mem.mp mem).1).elim
    (e.positiveA p) (e.positiveB p)
  have lim := e.short_removed o data mem whereAt
  rcases tri with ⟨hc,hb⟩|⟨hc,ha⟩
  · exact isolated_half pos data (e.labelsA p) (lim.2 hb) hc mem hidden
  · rw [add_comm]
    apply isolated_half pos data.flip (e.labelsB p) (lim.1 ha) hc
    · rwa [totalSizes,add_comm,add_comm (differences B V 2),←totalSizes]
    · rwa [add_comm]

theorem DifferentData.initial_triples (e : DifferentData A B U V) (o : ChangeOrder A B U V 2)
    (data : Weak (A+B) (U+V)) (S : Finset ℕ) (sub : S ⊆ totalSizes A B U V 2)
    (early : ∀ p∈S, initial (totalSizes A B U V 2) (A.card-2) p)
    (tri : ∀ p∈S, tripleAt A B p) : S.card≤rho (differences A U 2) (differences B V 2)+1 := by
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simp
  let q := S.max' ne
  have hq : q∈S := Finset.max'_mem _ _
  have half (p : ℕ) (hp : p∈S.erase q) :
      halfTest (differences A U 2+differences B V 2) p := by
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hp
    have lt : p<q := lt_of_le_of_ne (Finset.le_max' S p hm) hn
    apply e.triple_half o data (sub hm) (Or.inl (early p hm)) (tri p hm)
    rintro ⟨z,hz,bad⟩
    have ev := (e.family o).initial_value (p:=q) (z:=z) (by rw [profile_card]; exact early q hq)
      (fun i _ le => e.restriction o data i (by omega) (tests_mono (lt.trans_le le) hz))
    exact bad (by rw [Pi.add_apply,ev.1,ev.2,zero_add]; rfl)
  have limit := (e.family o).half_rank (S.erase q) half
  rw [Finset.card_erase_of_mem hq] at limit
  omega

theorem DifferentData.all_triples (e : DifferentData A B U V) (o : ChangeOrder A B U V 2)
    (data : Weak (A+B) (U+V)) (S : Finset ℕ) (sub : S ⊆ totalSizes A B U V 2)
    (one : rho (differences A U 2) (differences B V 2)=1)
    (tri : ∀ p∈S, tripleAt A B p) : S.card≤2 := by
  let F := differences A U 2
  let G := differences B V 2
  let test := visibleAt (F+G)
  have first : (S.filter test).card ≤ rho F G := by
    apply (e.family o).triangular
    intro p hp
    obtain ⟨z,hz,ne⟩ := (Finset.mem_filter.mp hp).2
    refine ⟨point F G z,ne,?_⟩
    intro q _ lt
    exact e.restriction o data q (by omega) (tests_mono lt hz)
  have second : (S.filter (fun p => ¬test p)).card ≤ rho F G := by
    apply (e.family o).half_rank
    intro p hp
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hp
    exact e.triple_half o data (sub hm) (Or.inr one) (tri p hm) hn
  have hc := Finset.card_filter_add_card_filter_not (s:=S) test
  change rho F G=1 at one
  omega

end D7.RowRec
