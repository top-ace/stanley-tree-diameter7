import D7.Colourings

/-!
# From equality of ordinary proper-colouring polynomials to edge allocation

The proof conditions the proper-colouring sum on the colour of the root.
The contribution of a retained edge is negative. Summing over the root
colour closes its component and recovers the corresponding power sum.
-/

noncomputable section
open scoped Classical
open SimpleGraph
namespace D7.Colours
open D7.Palette D7.Cuts D7.Edges D7.Graph

variable {ι : Type} [Fintype ι] (w : ι → ℚ)

def marked (c : ι) (r : Record) : ℚ :=
  (-1)^r.extra * (w c)^(r.extra+1) * probe w (Power.term r.closed)

lemma term_add (p s : Part) : Power.term (p+s) = Power.term p * Power.term s := by
  simp only [Power.term, Multiset.map_add,Multiset.prod_add]

lemma close_factor (r : Record) :
    probe w (Power.term (close r)) =
      (-1)^r.extra * moment w (r.extra+1) * probe w (Power.term r.closed) := by
  rw [close,← Multiset.singleton_add,term_add,map_mul]
  have h (j : ℕ) : Power.term {j} = MvPolynomial.X j := by simp [Power.term]
  rw [h]
  simp only [probe,MvPolynomial.eval₂Hom_X',sign,Nat.add_sub_cancel]

lemma sum_marked (r : Record) : ∑ c, marked w c r = probe w (Power.term (close r)) := by
  rw [close_factor]
  simp only [marked,moment,Finset.sum_mul,Finset.mul_sum]

lemma join_marked (c : ι) (u v : Record) :
    marked w c (join u v) + marked w c (dropEdge u v) =
      marked w c u * (probe w (Power.term (close v)) - marked w c v) := by
  simp only [marked,join,dropEdge,term_add,map_mul,pow_add,pow_one]
  ring

def view (t : Table) : ℚ := (t.map (fun r => probe w (Power.term (close r)))).sum
def coloured (c : ι) (t : Table) : ℚ := (t.map (marked w c)).sum

lemma view_eq (t : Table) : view w t = ∑ c, coloured w c t := by
  induction t with
  | nil => simp [coloured,view]
  | cons r t ih =>
    unfold view coloured at *
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih,sum_marked]

lemma probe_table (t : Table) :
    probe w (Power.encode (fun _ => 1) (data t)) = view w t := by
  induction t with
  | nil => simp [data,view]
  | cons r t ih =>
    have eq : data (r::t) = close r ::ₘ data t := rfl
    have step : view w (r::t) = probe w (Power.term (close r)) + view w t := by
      simp [view]
    rw [step,eq,← Multiset.singleton_add,map_add,map_add,ih]
    simp [Power.encode]

lemma sum_expand {α : Type} (l : List α) (f : Record → ℚ) (g : α → Table) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

lemma sum_difference {α : Type} (l : List α) (f g : α → ℚ) :
    (l.map (fun x => f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

lemma coloured_graft (s t : Table) (c : ι) :
    coloured w c (graft s t) = coloured w c s * (view w t - coloured w c t) := by
  simp only [coloured,graft,sum_expand,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,join_marked,List.sum_map_mul_left,sum_difference,
    List.sum_map_mul_right,view]

def Agrees (G : Pointed) (t : Table) : Prop :=
  ∀ c, fixed G.graph G.root w c = coloured w c t

lemma forget {G : Pointed} {t : Table} (h : Agrees w G t) :
    csf G.graph w = view w t := by
  rw [← all_colours _ G.root,view_eq]
  exact Fintype.sum_congr _ _ h

lemma agree_leaf : Agrees w one leaf := by
  intro c
  rw [fixed_one]
  simp [coloured,marked,leaf,Power.term]

lemma agree_step {G H : Pointed} {s t : Table} (hg : Agrees w G s) (hh : Agrees w H t) :
    Agrees w (attach G H) (graft s t) := by
  intro c
  change fixed (glue G.graph H.graph G.root H.root true) (Sum.inl G.root) w c = _
  rw [fixed_glue, hg c, hh c, forget w hh, coloured_graft]

lemma agree_build (n : ℕ) (h : ∀ s : Shape n, Agrees w (realize n s) (rooted n s))
    (l : List (Shape n)) : Agrees w (build (realize n) l) (sprout (rooted n) l) := by
  induction l with
  | nil => exact agree_leaf w
  | cons a l ih => exact agree_step w ih (h a)

lemma agree_realize (n : ℕ) (s : Shape n) : Agrees w (realize n s) (rooted n s) := by
  induction n with
  | zero => exact agree_leaf w
  | succ n ih => exact agree_build w n ih (Multiset.toList s)

lemma agree_half {n : ℕ} (s : Multiset (Shape n)) :
    Agrees w (half s) (centre s) :=
  agree_build w n (agree_realize w n) s.toList

theorem expansion {n : ℕ} (s t : Multiset (Shape n)) :
    csf (whole s t).graph w = probe w (Power.ordinary (whole s t).graph) := by
  rw [←Power.unsigned_read,all_subgraphs,cutTable,probe_table]
  exact forget w (agree_step w (agree_half w s) (agree_half w t))

variable {A B : Type} [Fintype A] [Fintype B] {G : SimpleGraph A} {H : SimpleGraph B}

theorem on_presentation {n : ℕ} {s t : Multiset (Shape n)} (g : Presents G s t) :
    csf G w = probe w (Power.ordinary G) := by
  obtain ⟨e⟩ := g
  rw [csf_iso e,←Power.unsigned_read,iso_invariant e,Power.unsigned_read,expansion]

/-- Equality on all finite palettes with independently chosen rational weights. -/
def SameCSF {A B : Type} [Fintype A] [Fintype B] (G : SimpleGraph A) (H : SimpleGraph B) :=
  ∀ (ι : Type) [Fintype ι] (w : ι → ℚ), csf G w = csf H w

theorem ordinary_iff {n m : ℕ} {s t : Multiset (Shape n)} {u v : Multiset (Shape m)}
    (g : Presents G s t) (h : Presents H u v) :
    SameCSF G H ↔ Power.ordinary G = Power.ordinary H := by
  constructor
  · intro eq
    apply separates
    intro I _ x
    rw [←on_presentation x g,←on_presentation x h]
    exact eq I x
  · intro eq I _ x
    rw [on_presentation x g,on_presentation x h,eq]

/-- General allocation at a distinguished edge. -/
theorem separate_edge {n : ℕ} {s t u v : Multiset (Shape n)}
    (g : Presents G s t) (h : Presents H u v) (pool : s+t=u+v)
    (eq : SameCSF G H) :
    (s=u ∧ t=v ∨ s=v ∧ t=u) ∧ Nonempty (G ≃g H) :=
  Power.edge_separation G H g h pool ((ordinary_iff g h).mp eq)

/-- In the diameter-seven application both forests have height at most two. -/
theorem separate_central_edge {s t u v : Multiset (Shape 2)}
    (g : Presents G s t) (h : Presents H u v) (pool : s+t=u+v)
    (eq : SameCSF G H) :
    (s=u ∧ t=v ∨ s=v ∧ t=u) ∧ Nonempty (G ≃g H) :=
  separate_edge g h pool eq

end D7.Colours
