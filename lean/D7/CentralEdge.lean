import D7.Bridge

/-!
# An unoriented distinguished edge, using polynomial equality

Finite-variable chromatic symmetric polynomials are defined by summing
the monomials of all proper assignments. The isomorphism in the conclusion
takes the specified edge to the specified edge, allowing a reversal.
-/

noncomputable section
open scoped Classical
open SimpleGraph MvPolynomial
namespace D7
open Edges Graph Colours

variable {A B : Type} [Fintype A] [Fintype B] {G : SimpleGraph A} {H : SimpleGraph B}

/-- The ordinary chromatic symmetric function in the first n variables. -/
def chromatic (G : SimpleGraph A) (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ f : A → Fin n, if proper G f then ∏ v, MvPolynomial.X (f v) else 0

def EqualChromatic (G : SimpleGraph A) (H : SimpleGraph B) :=
  ∀ n : ℕ, chromatic G n = chromatic H n

lemma palette_value (G : SimpleGraph A) {n : ℕ} (w : Fin n → ℚ) :
    eval₂Hom (Int.castRingHom ℚ) w (chromatic G n) = csf G w := by
  unfold chromatic csf
  rw [map_sum]
  apply Fintype.sum_congr
  intro f
  by_cases hp : proper G f
  · simp [hp,contribution,map_prod]
  · simp [hp,contribution]

lemma change_palette (G : SimpleGraph A) {I J : Type} [Fintype I] [Fintype J]
    (w : I → ℚ) (e : I ≃ J) : csf G w = csf G (w ∘ e.symm) := by
  unfold csf
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl A) e)
  intro f
  have hp : proper G (e ∘ f) ↔ proper G f := by
    constructor
    · intro h u v a same
      exact h a (congrArg e same)
    · intro h u v a same
      exact h a (e.injective same)
  change contribution G w f = contribution G (w ∘ e.symm) (e ∘ f)
  simp [contribution,hp]

theorem palette_iff : EqualChromatic G H ↔ SameCSF G H := by
  constructor
  · intro he I _ w
    rw [change_palette G w (Fintype.equivFin I), change_palette H w (Fintype.equivFin I),
        ← palette_value, ← palette_value,he]
  · intro he n
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    apply MvPolynomial.funext
    intro w
    rw [eval_map,eval_map]
    exact (palette_value G w).trans ((he _ w).trans (palette_value H w).symm)

theorem cut_iff {n m : ℕ} {s t : Multiset (Shape n)} {u v : Multiset (Shape m)}
    (g : Presents G s t) (h : Presents H u v) :
    EqualChromatic G H ↔ Power.ordinary G = Power.ordinary H :=
  palette_iff.trans (ordinary_iff g h)

def leftEnd {n : ℕ} (s t : Multiset (Shape n)) : (whole s t).V := Sum.inl (half s).root
def rightEnd {n : ℕ} (s t : Multiset (Shape n)) : (whole s t).V := Sum.inr (half t).root

def AtEdge (G : SimpleGraph A) (a b : A) {n : ℕ} (s t : Multiset (Shape n)) :=
  ∃ e : G ≃g (whole s t).graph, e a = leftEnd s t ∧ e b = rightEnd s t

omit [Fintype A] in
lemma is_edge {a b : A} {n : ℕ} {s t : Multiset (Shape n)}
    (g : AtEdge G a b s t) : G.Adj a b := by
  obtain ⟨e,ha,hb⟩ := g
  apply e.map_adj_iff.mp
  rw [ha,hb]
  exact ⟨rfl,rfl,rfl⟩

theorem allocation {n : ℕ} {s t u v : Multiset (Shape n)}
    {a b : A} {c d : B} (g : AtEdge G a b s t) (h : AtEdge H c d u v)
    (pool : s+t=u+v) (eq : EqualChromatic G H) :
    ∃ e : G ≃g H,
      (s=u ∧ t=v ∧ e a=c ∧ e b=d) ∨ (s=v ∧ t=u ∧ e a=d ∧ e b=c) := by
  obtain ⟨p,pa,pb⟩ := g
  obtain ⟨q,qc,qd⟩ := h
  have hg : Presents G s t := ⟨p⟩
  have hh : Presents H u v := ⟨q⟩
  rcases (separate_edge hg hh pool (palette_iff.mp eq)).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨p.trans q.symm,Or.inl ⟨rfl,rfl,?_,?_⟩⟩
    · rw [RelIso.trans_apply,pa,←qc,q.symm_apply_apply]
    · rw [RelIso.trans_apply,pb,←qd,q.symm_apply_apply]
  · let r : (whole s t).graph ≃g (whole t s).graph :=
      flip (half s).graph (half t).graph (half s).root (half t).root true
    have l : r (leftEnd s t) = rightEnd t s := rfl
    have r' : r (rightEnd s t) = leftEnd t s := rfl
    refine ⟨(p.trans r).trans q.symm,Or.inr ⟨rfl,rfl,?_,?_⟩⟩
    · rw [RelIso.trans_apply,RelIso.trans_apply,pa,l,←qd,q.symm_apply_apply]
    · rw [RelIso.trans_apply,RelIso.trans_apply,pb,r',←qc,q.symm_apply_apply]

/-- The central-edge step at diameter seven. The recovery of the common
branch pool from the chromatic invariant is a separate hypothesis. -/
theorem central_edge {s t u v : Multiset (Shape 2)}
    {a b : A} {c d : B} (g : AtEdge G a b s t) (h : AtEdge H c d u v)
    (pool : s+t=u+v) (eq : EqualChromatic G H) :
    ∃ e : G ≃g H,
      (s=u ∧ t=v ∧ e a=c ∧ e b=d) ∨ (s=v ∧ t=u ∧ e a=d ∧ e b=c) :=
  allocation g h pool eq

end D7
