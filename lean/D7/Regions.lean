import D7.Gluing

/-!
# Counting components as sets of vertices

Finsets remove the repeated copies of a component reached from its
different vertices. Taking the cardinality only after this step preserves
the multiplicity of distinct components of the same size.
-/

noncomputable section
open scoped Classical
open SimpleGraph Sum
namespace D7.Graph
open D7.Cuts

variable {A B : Type} [Fintype A] [Fintype B]
  (G : SimpleGraph A) (H : SimpleGraph B) (a : A) (b : B) (k : Bool)

def region (x : A) : Finset A := Finset.univ.filter (G.Reachable x)

@[simp] theorem mem_region {x y : A} : y ∈ region G x ↔ G.Reachable x y := by
  simp [region]

lemma region_pos (x : A) : 0 < (region G x).card :=
  Finset.card_pos.mpr ⟨x, (mem_region G).mpr Reachable.rfl⟩

lemma region_eq {x y : A} (h : G.Reachable x y) : region G x = region G y := by
  ext z
  simp only [mem_region]
  exact ⟨fun e => h.symm.trans e, fun e => h.trans e⟩

def blocks : Finset (Finset A) := Finset.univ.image (region G)

def rest : Finset (Finset A) :=
  (Finset.univ.filter (fun x => ¬ G.Reachable a x)).image (region G)

lemma mem_blocks {s : Finset A} : s ∈ blocks G ↔ ∃ x, region G x = s := by
  simp [blocks]

lemma mem_rest {s : Finset A} : s ∈ rest G a ↔ ∃ x, ¬ G.Reachable a x ∧ region G x = s := by
  simp [rest]

lemma missing : region G a ∉ rest G a := by
  rw [mem_rest]
  rintro ⟨x,h,e⟩
  apply h
  apply Reachable.symm
  rw [← mem_region,e]
  exact (mem_region G).mpr Reachable.rfl

lemma split_blocks : blocks G = insert (region G a) (rest G a) := by
  ext s
  rw [Finset.mem_insert,mem_blocks,mem_rest]
  constructor
  · rintro ⟨x,rfl⟩
    by_cases h : G.Reachable a x
    · exact Or.inl (region_eq G h).symm
    · exact Or.inr ⟨x,h,rfl⟩
  · rintro (rfl|⟨x,_,rfl⟩)
    · exact ⟨a,rfl⟩
    · exact ⟨x,rfl⟩

def sizes {V : Type} (s : Finset (Finset V)) := s.val.map Finset.card
def profile : Part := sizes (blocks G)
def record : Record := ⟨(region G a).card - 1, sizes (rest G a)⟩

theorem close_record : close (record G a) = profile G := by
  unfold profile
  rw [split_blocks G a]
  simp only [sizes, Finset.insert_val_of_notMem (missing G a), Multiset.map_cons,
    close,record,Nat.sub_add_cancel (region_pos G a)]

def inclL (A B : Type) : Finset A ↪ Finset (A ⊕ B) where
  toFun s := s.disjSum ∅
  inj' _ _ h := (Finset.disjSum_inj.mp h).1

def inclR (A B : Type) : Finset B ↪ Finset (A ⊕ B) where
  toFun t := Finset.disjSum ∅ t
  inj' _ _ h := (Finset.disjSum_inj.mp h).2

lemma origin :
    region (glue G H a b k) (inl a) =
    (region G a).disjSum (if k then region H b else ∅) := by
  ext i
  cases i with
  | inl x => rw [Finset.inl_mem_disjSum,mem_region,mem_region,left_iff]
  | inr y =>
    rw [Finset.inr_mem_disjSum,mem_region,across_iff]
    cases k <;> simp [Reachable.rfl]

lemma detachedL (x : A) (h : ¬ G.Reachable a x) :
    region (glue G H a b k) (inl x) = inclL A B (region G x) := by
  change _ = (region G x).disjSum (∅ : Finset B)
  ext i
  cases i with
  | inl u => rw [Finset.inl_mem_disjSum,mem_region,mem_region,left_iff]
  | inr v =>
    rw [Finset.inr_mem_disjSum,mem_region,across_iff]
    simp [show ¬ G.Reachable x a from mt Reachable.symm h]

lemma detachedR (y : B) (h : ¬(k=true ∧ H.Reachable b y)) :
    region (glue G H a b k) (inr y) = inclR A B (region H y) := by
  change _ = Finset.disjSum (∅ : Finset A) (region H y)
  ext i
  cases i with
  | inl u =>
    rw [Finset.inl_mem_disjSum,mem_region,reachable_comm,across_iff]
    exact iff_of_false (fun e => h ⟨e.1,e.2.2⟩) (Finset.notMem_empty _)
  | inr v => rw [Finset.inr_mem_disjSum, mem_region,mem_region,right_iff]

lemma eligible {s : Finset B} :
    s ∈ (if k then rest H b else blocks H) ↔
      ∃ y, ¬(k=true ∧ H.Reachable b y) ∧ region H y=s := by
  cases k <;> simp [mem_rest,mem_blocks]

lemma remaining :
    rest (glue G H a b k) (inl a) =
    (rest G a).map (inclL A B) ∪
      (if k then rest H b else blocks H).map (inclR A B) := by
  ext s
  rw [mem_rest,Finset.mem_union,Finset.mem_map,Finset.mem_map]
  constructor
  · rintro ⟨x,h,rfl⟩
    cases x with
    | inl u =>
      rw [left_iff] at h
      exact Or.inl ⟨_,(mem_rest G a).mpr ⟨u,h,rfl⟩,(detachedL G H a b k u h).symm⟩
    | inr v =>
      rw [across_iff] at h
      have ht : ¬(k=true ∧ H.Reachable b v) := fun e => h ⟨e.1,Reachable.rfl,e.2⟩
      exact Or.inr ⟨_,(eligible H b k).mpr ⟨v,ht,rfl⟩,(detachedR G H a b k v ht).symm⟩
  · rintro (⟨u,h,rfl⟩|⟨v,h,rfl⟩)
    · obtain ⟨x,hx,rfl⟩ := (mem_rest G a).mp h
      exact ⟨inl x,mt (left_iff G H a b k _ _).mp hx,detachedL G H a b k x hx⟩
    · obtain ⟨y,hy,rfl⟩ := (eligible H b k).mp h
      refine ⟨inr y,?_,detachedR G H a b k y hy⟩
      rw [across_iff]
      exact fun e => hy ⟨e.1,e.2.2⟩

omit [Fintype B] in
lemma lengths (s : Finset (Finset B)) :
    sizes ((rest G a).map (inclL A B) ∪ s.map (inclR A B)) = sizes (rest G a) + sizes s := by
  have hd : Disjoint ((rest G a).map (inclL A B)) (s.map (inclR A B)) := by
    rw [Finset.disjoint_left]
    intro t h₁ h₂
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨v,_,e⟩ := Finset.mem_map.mp h₂
    obtain ⟨x,_,rfl⟩ := (mem_rest G a).mp hu
    have empty : region G x = ∅ := (Finset.disjSum_inj.mp e).1.symm
    have hp := region_pos G x
    simp [empty] at hp
  rw [← Finset.disjUnion_eq_union _ _ hd]
  change Multiset.map Finset.card
    (((rest G a).val.map (inclL A B)) + s.val.map (inclR A B)) = _
  rw [Multiset.map_add,Multiset.map_map,Multiset.map_map]
  have e : Finset.card ∘ (inclL A B) = Finset.card := by
    funext x
    change (x.disjSum (∅ : Finset B)).card = x.card
    simp
  have f : Finset.card ∘ (inclR A B) = Finset.card := by
    funext x
    change (Finset.disjSum (∅ : Finset A) x).card = x.card
    simp
  rw [e,f]
  rfl

theorem keep_record :
    record (glue G H a b true) (inl a) = join (record G a) (record H b) := by
  unfold record join
  rw [origin,remaining,lengths]
  simp only [ite_true,Finset.card_disjSum]
  have := region_pos G a
  have := region_pos H b
  congr 1
  omega

theorem drop_record :
    record (glue G H a b false) (inl a) = dropEdge (record G a) (record H b) := by
  rw [dropEdge,close_record]
  unfold record
  rw [origin,remaining,lengths]
  simp [profile]

end D7.Graph
