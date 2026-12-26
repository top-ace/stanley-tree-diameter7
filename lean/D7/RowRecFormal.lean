import D7.RowRecFormula
import D7.RowRecHead
import D7.RowRecMerge
import D7.RowRecRecover
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The formal single-side statements

All coordinates are independent here. Each hypothesis about a star
polynomial is one polynomial equality over the original coordinate ring.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

abbrev Coords := MvPolynomial ℕ ℚ

def labels : ℕ → Coords := MvPolynomial.X

def atLabels (x : ℕ → Poly) : Coords →+* Poly := MvPolynomial.eval₂Hom C x

lemma labels_apply (x : ℕ → Poly) : (atLabels x) ∘ labels = x :=
  funext (fun _ => MvPolynomial.eval₂Hom_X' _ _ _)

lemma labels_F (h : ℕ) (W : Side) (x : ℕ → Poly) :
    (F h labels W).map (atLabels x) = F h x W := by
  rw [specialize_F,labels_apply]

lemma labels_G (W : Side) (x : ℕ → Poly) :
    (G labels W).map (atLabels x) = G x W := by
  rw [specialize_G,labels_apply]

variable {A B : Side} {h j : ℕ}

theorem formal_known (h : ℕ) : Function.Injective (F h labels) := by
  intro A B eq
  apply known_head h
  rw [←labels_F,←labels_F,eq]

theorem formal_unknown (s : 2≤A.card) (pos : ∀ c ∈ A, 0<c.card)
    (eq : F h labels A=F j labels B) : h=j ∧ A=B := by
  apply unknown_head s pos
  intro x
  rw [←labels_F,←labels_F,eq]

theorem formal_nonconstant (same : profile A=profile B) (diff : nonconstant A)
    (eq : G labels A=G labels B) (agg : ∀ p, (group A p).sum=(group B p).sum) : A=B := by
  apply nonconstant_side same diff _ agg
  intro z
  rw [←labels_G,←labels_G,eq]

theorem formal_repeated (same : profile A=profile B) (diff : nonconstant A)
    (rep : ∃ p, 1<(profile A).count p) (eq : G labels A=G labels B) : A=B := by
  apply repeated_side same diff rep
  intro z
  rw [←labels_G,←labels_G,eq]

/-- If even one size is shared by the candidates, it fixes the missing
constant in the uniform specialization and therefore the whole profile. -/
theorem shared_size {p : ℕ} (ha : p ∈ profile A) (hb : p ∈ profile B)
    (eq : G labels A=G labels B) : profile A=profile B := by
  let x : ℕ → Poly := fun _ => 1
  have hg : G x A = G x B := by rw [←labels_G,←labels_G,eq]
  have vanish (W : Side) (hp : p∈profile W) : eval (-(p:Poly)) (full x W) = 0 := by
    obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hp
    obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem hc
    rw [full,Multiset.map_cons,product_cons,eval_mul,eval_add,eval_X,eval_C]
    simp [x,form_const]
  obtain ⟨a,h⟩ := (G_iff x A B).mp hg
  have hv := congrArg (eval (-(p:Poly))) h
  rw [eval_sub,vanish _ ha,vanish _ hb,sub_self,eval_C] at hv
  rw [←hv,map_zero] at h
  have he := product_injective (sub_eq_zero.mp h)
  have hx : form x = (fun c : Row => (c.card:Poly)) := by
    funext c
    simp [x,form_const]
  rw [hx] at he
  apply Multiset.map_injective (f:=Nat.cast (R:=Poly)) Nat.cast_injective
  simpa only [profile,Multiset.map_map,Function.comp_def] using he

end D7.RowRec
