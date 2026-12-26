import D7.PositiveDeck

/-!
# Forward differences in the binomial basis

Every split is counted with the multiplicity of the choices of
positions. No ordering or distinctness of the labels is imposed.
-/
noncomputable section
namespace D7.FD
open Trunk

variable {R : Type} [CommRing R]

def diff (L : Row) (f : Row → R) (c : Row) : R :=
  (L.antidiagonal.map fun p => (-1:R)^p.1.card * f (p.2+c)).sum

lemma empty (f : Row → R) (c : Row) : diff 0 f c=f c := by simp [diff]

lemma step (i : ℕ) (L : Row) (f : Row → R) (c : Row) :
    diff (i ::ₘ L) f c=diff L f (i ::ₘ c)-diff L f c := by
  rw [diff,diff,diff,Multiset.antidiagonal_cons,Multiset.map_add,Multiset.sum_add,
    Multiset.map_map,Multiset.map_map,sub_eq_add_neg]
  simp [pow_succ,←Multiset.sum_map_neg]

lemma plus (L : Row) (f g : Row → R) (c : Row) :
    diff L (fun s => f s+g s) c=diff L f c+diff L g c := by
  simp only [diff,mul_add,Multiset.sum_map_add]

lemma minus (L : Row) (f g : Row → R) (c : Row) :
    diff L (fun s => f s-g s) c=diff L f c-diff L g c := by
  simp only [diff,mul_sub,Multiset.sum_map_sub]

lemma scalar (L : Row) (f : Row → R) (r : R) (c : Row) :
    diff L (fun s => r * f s) c=r * diff L f c := by
  induction L using Multiset.induction_on generalizing c with
  | empty => simp [empty]
  | cons i L ih => simp only [step,ih,mul_sub]

lemma shift (i : ℕ) (L : Row) (f : Row → R) (c : Row) :
    diff L (fun s => f (i ::ₘ s)) c=diff L f (i ::ₘ c) := by
  simp only [diff,Multiset.add_cons]

lemma extension (i : ℕ) (L : Row) (f : Row → R) (c : Row) :
    diff (i ::ₘ L) f c=diff L (fun s => f (i ::ₘ s)-f s) c := by
  rw [step,minus,shift]

theorem product (L : Row) (f g : Row → R) (c : Row) :
    diff L (fun s => f s*g s) c =
      (L.antidiagonal.map fun p => diff p.1 f (p.2+c)*diff p.2 g c).sum := by
  induction L using Multiset.induction_on generalizing c with
  | empty => simp [empty]
  | cons i L ih =>
    rw [step,ih,ih,Multiset.antidiagonal_cons,Multiset.map_add,Multiset.sum_add,
      Multiset.map_map,Multiset.map_map,←Multiset.sum_map_sub,←Multiset.sum_map_add]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro p _
    simp [step]
    ring

theorem newton (f : Row → R) (c : Row) (s : Row) :
    (c.powerset.map (fun L => diff L f s)).sum=f (c+s) := by
  induction c using Multiset.induction_on generalizing s with
  | empty => simp [empty]
  | cons i c ih =>
    rw [Multiset.powerset_cons,Multiset.map_add,Multiset.sum_add,Multiset.map_map]
    simp only [Function.comp_apply,step,Multiset.sum_map_sub,ih,Multiset.add_cons,Multiset.cons_add]
    ring

lemma split_size {L : Row} {p : Row × Row} (h : p∈L.antidiagonal) :
    p.1.card+p.2.card=L.card := by rw [←Multiset.card_add,Multiset.mem_antidiagonal.mp h]

lemma split_end (L : Row) :
    L.antidiagonal.filter (fun p => p.1=0)={(0,L)} := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons i L ih =>
    rw [Multiset.antidiagonal_cons,Multiset.filter_add,Multiset.filter_map,Multiset.filter_map]
    simp [ih]

lemma parts (L : Row) :
    L.antidiagonal=(0,L) ::ₘ L.antidiagonal.filter (fun p => p.1≠0) := by
  have e := Multiset.filter_add_not (fun p : Row × Row => p.1=0) L.antidiagonal
  rw [split_end,Multiset.singleton_add] at e
  exact e.symm

end D7.FD
