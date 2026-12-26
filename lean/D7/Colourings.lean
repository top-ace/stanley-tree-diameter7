import D7.Palette
import Mathlib.Data.Fintype.Pi

/-!
# Weighted proper colourings, with one root colour specified

The sum runs over all assignments to the vertices. An assignment with
a monochromatic edge has weight zero. The bridge removes exactly the
assignments with matching endpoint colours.
-/

noncomputable section
open scoped Classical
open SimpleGraph Sum
namespace D7.Colours
open D7.Graph

variable {A B ι : Type} [Fintype A] [Fintype B] [Fintype ι]

def proper (G : SimpleGraph A) (f : A → ι) := ∀ ⦃u v⦄, G.Adj u v → f u ≠ f v

def contribution (G : SimpleGraph A) (w : ι → ℚ) (f : A → ι) :=
  if proper G f then ∏ v, w (f v) else 0

def csf (G : SimpleGraph A) (w : ι → ℚ) := ∑ f, contribution G w f

def atRoot (G : SimpleGraph A) (a : A) (w : ι → ℚ) (c : ι) (f : A → ι) :=
  if f a = c then contribution G w f else 0

def fixed (G : SimpleGraph A) (a : A) (w : ι → ℚ) (c : ι) := ∑ f, atRoot G a w c f

lemma all_colours (G : SimpleGraph A) (a : A) (w : ι → ℚ) :
    ∑ c, fixed G a w c = csf G w := by
  unfold fixed csf
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ (fun f => ?_)
  exact Fintype.sum_ite_eq (f a) (fun _ => contribution G w f)

omit [Fintype A] [Fintype B] [Fintype ι] in
lemma proper_glue (G : SimpleGraph A) (H : SimpleGraph B) (a : A) (b : B)
    (f : A ⊕ B → ι) :
    proper (glue G H a b true) f ↔
      proper G (f ∘ inl) ∧ proper H (f ∘ inr) ∧ f (inl a) ≠ f (inr b) := by
  constructor
  · intro h
    exact ⟨fun {x y} e => h (u:=inl x) (v:=inl y) e,
      fun {x y} e => h (u:=inr x) (v:=inr y) e, h ⟨rfl,rfl,rfl⟩⟩
  · rintro ⟨hg,hh,ne⟩ (x|x) (y|y) e
    · exact hg (u:=x) (v:=y) e
    · obtain ⟨_,rfl,rfl⟩ := e
      exact ne
    · obtain ⟨_,rfl,rfl⟩ := e
      exact ne.symm
    · exact hh (u:=x) (v:=y) e

omit [Fintype ι] in
lemma term_glue (G : SimpleGraph A) (H : SimpleGraph B) (a : A) (b : B)
    (w : ι → ℚ) (c : ι) (f : A ⊕ B → ι) :
    atRoot (glue G H a b true) (inl a) w c f =
    atRoot G a w c (f ∘ inl) *
      (contribution H w (f ∘ inr)-atRoot H b w c (f ∘ inr)) := by
  unfold atRoot contribution
  rw [proper_glue,Fintype.prod_sum_type]
  by_cases ha : f (inl a)=c
  · subst c
    by_cases he : f (inl a)=f (inr b)
    · simp [Function.comp_def,he]
    · by_cases hg : proper G (f ∘ inl) <;> by_cases hh : proper H (f ∘ inr) <;>
        simp [hg,hh,he,Ne.symm he]
  · simp [ha]

lemma fixed_glue (G : SimpleGraph A) (H : SimpleGraph B) (a : A) (b : B)
    (w : ι → ℚ) (c : ι) :
    fixed (glue G H a b true) (inl a) w c =
      fixed G a w c * (csf H w - fixed H b w c) := by
  calc
    _ = ∑ p : (A → ι) × (B → ι), atRoot G a w c p.1 *
            (contribution H w p.2 - atRoot H b w c p.2) := by
      unfold fixed
      let : DecidableEq (A ⊕ B) := fun u v => Classical.propDecidable (u=v)
      apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow A B ι)
      exact term_glue G H a b w c
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,csf,fixed]

lemma fixed_one (w : ι → ℚ) (c : ι) : fixed one.graph one.root w c = w c := by
  have proper_one (f : Unit → ι) : proper (⊥ : SimpleGraph Unit) f :=
    fun {_ _} h => False.elim h
  change fixed (⊥ : SimpleGraph Unit) () w c = _
  unfold fixed
  calc
    _ = ∑ i : ι, if i=c then w i else 0 := by
      let : DecidableEq Unit := fun u v => Classical.propDecidable (u=v)
      apply Fintype.sum_equiv (Equiv.funUnique Unit ι)
      intro f
      simp [atRoot,contribution,proper_one]
    _ = _ := Fintype.sum_ite_eq' c w

lemma csf_iso {G : SimpleGraph A} {H : SimpleGraph B} (e : G ≃g H)
    (w : ι → ℚ) : csf G w = csf H w := by
  unfold csf
  apply Fintype.sum_equiv (Equiv.arrowCongr e.toEquiv (Equiv.refl ι))
  intro f
  let g := f ∘ e.symm
  have eg (v : A) : g (e v) = f v := by simp [g]
  have hp : proper G f ↔ proper H g := by
    constructor
    · intro h x y adj
      exact h (e.symm.map_adj_iff.mpr adj)
    · intro h x y adj
      simpa only [eg] using h (e.map_adj_iff.mpr adj)
  have he : (∏ v, w (f v)) = ∏ v, w (g v) :=
    Fintype.prod_equiv e.toEquiv _ _ (fun v => congrArg w (eg v).symm)
  change contribution G w f = contribution H w g
  simp only [contribution, hp,he]

end D7.Colours
