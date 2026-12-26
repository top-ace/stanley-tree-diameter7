import D7.RowRecPerturb

/-!
# Identification of the positive head

In the two-row case translate all coordinates by the same indeterminate.
After pairing the sizes, the discrepancies between corresponding rows
are constant in that indeterminate. Evaluation at the first head separates
the constant equation and its linearization without assuming that the
two head intervals are disjoint.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R : Type*} [CommRing R]

lemma F_pair [Nontrivial R] (h : ℕ) (x : ℕ → R) (c d : Row) :
    F h x {c,d} =
      C (form x c * form x d) + C (form x c + form x d) * (X + C (x h)) +
        (X+C (x h))*(X+C (x (h+1))) := by
  have bound : (full x {c,d}).support ⊆ Finset.range 3 := by
    intro i hi
    have hh := le_natDegree_of_mem_supp _ hi
    rw [full_degree] at hh
    simp at hh
    exact Finset.mem_range.mpr (by omega)
  have e : full x {c,d} = (X+C (form x c))*(X+C (form x d)) := by
    simp [full,product]
  have top := (product_monic (({c,d} : Side).map (form x))).coeff_natDegree
  change (full x {c,d}).coeff (full x {c,d}).natDegree = 1 at top
  rw [full_degree] at top
  change (full x {c,d}).coeff 2 = 1 at top
  rw [F,transform_apply,sum_eq_of_subset _ (by simp) bound,Finset.sum_range_succ,
    Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,top,e]
  simp [rising,Finset.prod_range_succ,add_mul,coeff_zero_eq_eval_zero,eval_mul]
  ring

lemma pair_linear [Nontrivial R] (h : ℕ) (x : ℕ → R) (c d : Row) :
    (F h x {c,d}).coeff 1 = form x c + form x d + x h + x (h+1) := by
  rw [F_pair]
  simp [add_mul]
  ring

lemma pair_point [Nontrivial R] (h : ℕ) (x : ℕ → R) (c d : Row) (u : R) :
    eval u (F h x {c,d}) =
      (form x c+u+x h)*(form x d+u+x h)+(u+x h)*(x (h+1)-x h) := by
  rw [F_pair]
  simp [eval_mul]
  ring

def translate (x : ℕ → ℚ) (i : ℕ) : Poly := C (x i)+X

lemma form_translate (x : ℕ → ℚ) (c : Row) :
    form (translate x) c = C (form x c)+C (c.card:ℚ)*X := by
  induction c using Multiset.induction_on with
  | empty => simp [form]
  | cons i c ih =>
    rw [form,Multiset.map_cons,Multiset.sum_cons,←form,ih,Multiset.card_cons,
      show form x (i ::ₘ c) = x i + form x c by simp [form]]
    simp [translate]
    ring

lemma pair_equations {h j : ℕ} {c d e f : Row} (ce : c.card=e.card) (df : d.card=f.card)
    (x : ℕ → ℚ) (eq : F h (translate x) {c,d} = F j (translate x) {e,f}) :
    Head.twoEquations (c.card:ℚ) (d.card:ℚ) (x h) (x (h+1)) (x j) (x (j+1)) := by
  let a := form x e - form x c - x h + x j
  let b := form x f - form x d - x h + x j
  have l := congrArg (fun P : Poly[X] => P.coeff 1) eq
  simp only [pair_linear,form_translate,translate,←ce,←df] at l
  have l₀ := congrArg (eval 0) l
  simp only [eval_add,eval_C,eval_X,eval_mul,mul_zero,add_zero] at l₀
  have sum : a+b = -x h+x (h+1)+x j-x (j+1) := by
    unfold a b
    linear_combination -l₀
  have t := congrArg (eval (-(translate x h))) eq
  rw [pair_point,pair_point] at t
  simp only [form_translate,translate,←ce,←df] at t
  have identity : C (b*form x c+a*form x d+a*b+(x j-x h)*(x (j+1)-x j)) +
      C (b*(c.card:ℚ)+a*(d.card:ℚ))*X = (0:Poly) := by
    unfold a b
    simp only [map_add,map_mul,map_sub]
    linear_combination -t
  have hw := congrArg (fun p : Poly => p.coeff 1) identity
  have hz := congrArg (eval 0) identity
  simp only [coeff_add,coeff_mul_X,coeff_C,ite_eq_right one_ne_zero,ite_true,zero_add,
    coeff_zero] at hw
  simp only [eval_add,eval_mul,eval_C,eval_X,mul_zero,add_zero,eval_zero] at hz
  refine ⟨a,b,form x c,form x d,sum,?_,?_⟩
  · linear_combination hw
  · linear_combination hz + (x h-x j)*sum

theorem pair_head {h j : ℕ} {c d e f : Row} (lt : h<j) (hc : 0<c.card)
    (ce : c.card=e.card) (df : d.card=f.card)
    (eq : ∀ x : ℕ → Poly, F h x {c,d} = F j x {e,f}) : False :=
  Head.two_rows (u:=(c.card:ℚ)) (v:=(d.card:ℚ)) (Nat.cast_ne_zero.mpr hc.ne') lt
    (fun x => pair_equations ce df x (eq (translate x)))

lemma exclude_smaller {h j : ℕ} {A B : Side} (lt : h<j) (s : 2≤A.card)
    (positive : ∀ c ∈ A, 0<c.card)
    (eq : ∀ x : ℕ → Poly, F h x A = F j x B) : False := by
  obtain ⟨n,f,g,rfl,rfl,he⟩ := paired (sizes (eq (fun _ => 1)))
  have pos (i : Fin n) : 0 < (f i).card :=
    positive _ (Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have hn : 2≤n := by simpa using s
  rcases eq_or_lt_of_le hn with h₂|h₃
  · subst n
    apply pair_head lt (pos 0) (he 0) (he 1)
    intro x
    simpa [List.ofFn_succ] using! eq x
  · exact larger_head lt h₃ f g pos he eq

/-- This is a test on one fixed coefficient ring. It uses arbitrary
polynomial substitutions of the label variables, including Z^i. -/
theorem unknown_head {h j : ℕ} {A B : Side} (s : 2≤A.card)
    (positive : ∀ c ∈ A, 0<c.card)
    (eq : ∀ x : ℕ → Poly, F h x A = F j x B) : h=j ∧ A=B := by
  have hs := sizes (eq (fun _ => 1))
  have e : A.card=B.card := by simpa using congrArg Multiset.card hs
  rcases lt_trichotomy h j with hlt|rfl|hgt
  · exact False.elim (exclude_smaller hlt s positive eq)
  · exact ⟨rfl,known_head _ (eq curve)⟩
  · have pos (d : Row) (hd : d ∈ B) : 0<d.card := by
      have hm : d.card ∈ A.map Multiset.card := by
        rw [hs]
        exact Multiset.mem_map.mpr ⟨d,hd,rfl⟩
      obtain ⟨c,hc,he⟩ := Multiset.mem_map.mp hm
      rw [←he]
      exact positive c hc
    exact False.elim (exclude_smaller hgt (by omega) pos (fun x => (eq x).symm))

end D7.RowRec
