import D7.RowRecFour

/-!
# Choosing the initial positions and bounding their local costs

The smaller side is charged in full. An entry on it with at most h
copies can be removed at an initial position. A larger group costs at
least h+2 together with its opposite group, for orders three and four.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

lemma choose_initial (S : Finset ℕ) (n : ℕ) (hn : 0<n) (card : n≤S.card) :
    ∃ P : Finset ℕ, P ⊆ S ∧ P.card=n ∧ ∀ p ∈ P, initial S (n-1) p := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_or_lt_of_le card with eq|lt
    · refine ⟨S,Finset.Subset.refl S,eq.symm,?_⟩
      intro p hp
      unfold initial
      rw [eq,←Finset.card_erase_of_mem hp]
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hm,hlt⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_erase.mpr ⟨hlt.ne,hm⟩
    · have ne := Finset.card_pos.mp (hn.trans lt)
      let x := S.max' ne
      have hx : x ∈ S := Finset.max'_mem _ _
      obtain ⟨P,hs,hc,hi⟩ := ih (S.erase x) (Finset.erase_ssubset hx)
        (by rw [Finset.card_erase_of_mem hx]; omega)
      refine ⟨P,hs.trans (Finset.erase_subset _ _),hc,?_⟩
      intro p hp
      have le : p≤x := Finset.le_max' S p (Finset.mem_of_mem_erase (hs hp))
      apply le_trans _ (hi p hp)
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hm,hlt⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(hlt.trans_le le).ne,hm⟩,hlt⟩

def totalSizes (A B U V : Side) (h : ℕ) :=
  moving (profile A+profile B) (differences A U h+differences B V h)

def largerCost (B V : Side) (h p : ℕ) :=
  charge (profile B) h (differences B V h) p

variable {A B U V : Side} {h p : ℕ}

lemma DifferentData.initial_set (e : DifferentData A B U V) (o : ChangeOrder A B U V h) :
    ∃ P : Finset ℕ, P ⊆ totalSizes A B U V h ∧ P.card=A.card-h+1 ∧
      ∀ p ∈ P, initial (totalSizes A B U V h) (A.card-h) p := by
  obtain ⟨pos,hb,_⟩ := e.budgets o
  exact choose_initial _ (A.card-h+1) (by omega) (Nat.add_le_add_left pos _ |>.trans hb)

lemma DifferentData.short_removed (e : DifferentData A B U V) (o : ChangeOrder A B U V h)
    (data : Weak (A+B) (U+V)) (mem : p∈totalSizes A B U V h)
    (whereAt : initial (totalSizes A B U V h) (A.card-h) p ∨
      rho (differences A U h) (differences B V h)=1) :
    ((profile A).count p≤h → group A p=group U p) ∧
    ((profile B).count p≤h → group B p=group V p) := by
  have lim := e.prefix o data p mem whereAt
  exact ⟨fun hA => group_identified e.left o.lowA (e.sizes o).pos hA
      (fun onA => not_lt_of_ge hA (by simpa only [group_card] using lim.1 onA)),
    fun hB => group_identified e.right o.lowB (e.sizes o).pos hB
      (fun onB => not_lt_of_ge hB (by simpa only [group_card] using lim.2 onB))⟩

lemma DifferentData.opposite_min (e : DifferentData A B U V) (o : ChangeOrder A B U V h)
    (data : Weak (A+B) (U+V)) (mem : p∈totalSizes A B U V h)
    (atP : initial (totalSizes A B U V h) (A.card-h) p) :
    ((profile A).count p≤h → minimumRows h≤(profile B).count p) ∧
    ((profile B).count p≤h → minimumRows h≤(profile A).count p) := by
  have lim := e.short_removed o data mem (Or.inl atP)
  have cases := (e.family o).moving_cases mem
  exact ⟨fun hs => isolated_minimum o.lower e.positiveB e.right o.lowB data.flip (lim.1 hs)
      (cases.resolve_left (group_off (lim.1 hs))),
    fun hs => isolated_minimum o.lower e.positiveA e.left o.lowA data (lim.2 hs)
      (cases.resolve_right (group_off (lim.2 hs)))⟩

lemma DifferentData.initial_price (e : DifferentData A B U V) (o : ChangeOrder A B U V h)
    (data : Weak (A+B) (U+V)) (ord : h=3 ∨ h=4)
    (mem : p∈totalSizes A B U V h) (atP : initial (totalSizes A B U V h) (A.card-h) p) :
    ((profile A).count p≤h → 2≤largerCost B V h p) ∧
    (h<(profile A).count p → h+2≤(profile A).count p+largerCost B V h p) := by
  have lim := e.opposite_min o data mem atP
  have le : (profile B).count p-h ≤ largerCost B V h p := charge_le _ _ _ _
  have m : minimumRows h=h+2 := by rcases ord with rfl|rfl <;> decide
  omega

end D7.RowRec
