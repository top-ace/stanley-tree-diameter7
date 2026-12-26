import D7.Presentation

/-!
# Pointed polynomials and uniqueness of a presentation

The open component is now used as an invariant of a graph with one
distinguished vertex. Knowing this polynomial at both ends determines
the ordered pair of branch multisets of any presentation. This step
uses the labelled graph, independently of the allocation argument.
-/

noncomputable section
open scoped Classical
open SimpleGraph Polynomial
namespace D7.Geometry
open Graph Edges Cuts

variable {A B : Type} [Fintype A] [Fintype B] {G : SimpleGraph A} {H : SimpleGraph B}

lemma record_unique {r s : Record} (he : r.extra = s.extra) (eq : close r = close s) :
    r=s := by
  obtain ⟨a,c⟩ := r
  obtain ⟨b,d⟩ := s
  change a=b at he
  subst b
  have e : c=d := (Multiset.cons_inj_right (a+1)).mp eq
  rw [e]

lemma record_iso (e : G ≃g H) (x : A) : record G x = record H (e x) := by
  apply record_unique
  · rw [record,record,←iso_region e,Finset.card_map]
  rw [close_record,close_record,iso_profile e]

def anchored (G : SimpleGraph A) (x : A) : P := q * response G x rootTerm

lemma anchored_iso (e : G ≃g H) (x : A) : anchored G x = anchored H (e x) := by
  rw [anchored,anchored]
  congr 1
  unfold response
  apply Fintype.sum_equiv (spanIso e)
  intro i
  exact congrArg rootTerm (record_iso (restricted e i) x)

variable {n : ℕ} {s t u v : Multiset (Shape n)} {a b : A}

def branchProduct (s : Multiset (Shape n)) : P := X * forest s

lemma anchored_value (s t : Multiset (Shape n)) :
    anchored (whole s t).graph (leftEnd s t) =
      rescale (branchProduct s * (branchProduct t + C y)) := by
  have e := fits_attach (fits_half s) (fits_half t) rootTerm
  change response (whole s t).graph (leftEnd s t) rootTerm =
    opened (graft (centre s) (centre t)) at e
  obtain ⟨_,a,_⟩ := centre_values s
  obtain ⟨m,b,_⟩ := centre_values t
  rw [anchored,e,opened_graft,m,mul_one,←mul_assoc,a,b,map_mul rescale (branchProduct s),map_add,rescale_C]
  rfl

lemma anchored_at (e : AtEdge G a b s t) :
    anchored G a = rescale (branchProduct s * (branchProduct t+C y)) := by
  obtain ⟨f,ha,_⟩ := e
  rw [anchored_iso f,ha,anchored_value]

omit [Fintype A] in
lemma reverse_edge (e : AtEdge G a b s t) : AtEdge G b a t s := by
  obtain ⟨f,ha,hb⟩ := e
  let g : (whole s t).graph ≃g (whole t s).graph :=
    flip (half s).graph (half t).graph (half s).root (half t).root true
  refine ⟨f.trans g,?_,?_⟩
  · rw [RelIso.trans_apply,hb]
    rfl
  rw [RelIso.trans_apply,ha]
  rfl

lemma branch_inj : Function.Injective (branchProduct (n:=n)) := by
  intro s t h
  exact forest_injective n (mul_left_cancel₀ (X_ne_zero : (X:P)≠0) h)

lemma positive_constant (s t : Multiset (Shape n)) :
    branchProduct s + branchProduct t + C y ≠ 0 := by
  intro eq
  have e := congrArg (eval 0) eq
  simp [branchProduct,y] at e

lemma unique_sides (h1 : branchProduct s*(branchProduct t+C y) =
                        branchProduct u*(branchProduct v+C y))
    (h2 : branchProduct t*(branchProduct s+C y) =
          branchProduct v*(branchProduct u+C y)) : s=u ∧ t=v := by
  have ne : (C y : P)≠0 := C_ne_zero.mpr (show y≠0 from X_ne_zero)
  have diff : branchProduct s - branchProduct u = branchProduct t - branchProduct v := by
    apply mul_left_cancel₀ ne
    linear_combination h1 - h2
  have hz : (branchProduct s-branchProduct u)*
      (branchProduct t+branchProduct u+C y)=0 := by
    linear_combination h1 + branchProduct u * diff
  have same := (mul_eq_zero.mp hz).resolve_right (positive_constant t u)
  exact ⟨branch_inj (sub_eq_zero.mp same),branch_inj (sub_eq_zero.mp (diff.symm.trans same))⟩

theorem fixed_edge (g : AtEdge G a b s t) (h : AtEdge G a b u v) : s=u ∧ t=v := by
  apply unique_sides
  · exact rescale_injective ((anchored_at g).symm.trans (anchored_at h))
  exact rescale_injective
    ((anchored_at (reverse_edge g)).symm.trans (anchored_at (reverse_edge h)))

end D7.Geometry
