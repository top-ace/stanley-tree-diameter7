import D7.RowRecBook

/-!
# Naming the moving sizes without losing multiplicities

A permutation of the list of counts determines a corresponding ordering
of distinct sizes. Equal counts do not force equal sizes.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

variable {B V : Side} {h p a b c : ℕ}

lemma copies_map {xs : List ℕ} (perm : (copies B V h p).Perm xs) :
    (remaining B V h p).val.map (fun q => (profile B).count q)=↑xs := by
  rw [←Finset.coe_toList,Multiset.map_coe]
  exact Multiset.coe_eq_coe.mpr perm

lemma copies_one (eq : copies B V h p=[a]) :
    ∃ x, remaining B V h p={x} ∧ (profile B).count x=a := by
  have hc := copies_map (B:=B) (V:=V) (h:=h) (p:=p) (List.Perm.of_eq eq)
  rw [Multiset.coe_singleton] at hc
  obtain ⟨x,hx,ha⟩ := Multiset.map_eq_singleton.mp hc
  exact ⟨x,Finset.val_injective hx,ha⟩

lemma copies_two (perm : (copies B V h p).Perm [a,b]) :
    ∃ x y, x≠y ∧ remaining B V h p={x,y} ∧ (profile B).count x=a ∧ (profile B).count y=b := by
  let K := remaining B V h p
  have hc := copies_map perm
  obtain ⟨x,hx,ha,ht⟩ := (Multiset.map_eq_cons _ _ {b} a).mpr hc
  obtain ⟨y,hy,hb⟩ := Multiset.map_eq_singleton.mp ht
  have eq : K.val=x ::ₘ {y} := by rw [←hy,Multiset.cons_erase hx]
  have ne : x≠y := by
    have hn := K.nodup
    rw [eq] at hn
    simpa using hn
  refine ⟨x,y,ne,?_,ha,hb⟩
  change K={x,y}
  ext i
  change i∈K.val ↔ _
  rw [eq]
  simp

lemma copies_three (perm : (copies B V h p).Perm [a,b,c]) :
    ∃ x y z, x≠y ∧ x≠z ∧ y≠z ∧ remaining B V h p={x,y,z} ∧
      (profile B).count x=a ∧ (profile B).count y=b ∧ (profile B).count z=c := by
  let K := remaining B V h p
  have hc := copies_map perm
  obtain ⟨x,hx,ha,ht⟩ := (Multiset.map_eq_cons _ _ (b ::ₘ {c}) a).mpr hc
  obtain ⟨y,hy,hb,hu⟩ := (Multiset.map_eq_cons _ _ {c} b).mpr ht
  obtain ⟨z,hz,hc'⟩ := Multiset.map_eq_singleton.mp hu
  have eq : K.val=x ::ₘ y ::ₘ {z} := by
    rw [←hz,Multiset.cons_erase hy,Multiset.cons_erase hx]
  have ne : (x≠y ∧ x≠z) ∧ y≠z := by
    have hn := K.nodup
    rw [eq] at hn
    simpa using hn
  refine ⟨x,y,z,ne.1.1,ne.1.2,ne.2,?_,ha,hb,hc'⟩
  change K={x,y,z}
  ext i
  change i∈K.val ↔ _
  rw [eq]
  simp

lemma larger_empty (hg : mark (movingSide B V h) p=0)
    (zero : (profile B).count p+unused B V h p=0) :
    lin p^((profile B).count p)*base (extra B V h p)=1 ∧
    lin p^((profile B).count p-h*mark (movingSide B V h) p)*base (extra B V h p)=1 := by
  have he : (extra B V h p).card=0 := by rw [extra_card]; omega
  rw [hg,mul_zero,Nat.sub_zero,show (profile B).count p=0 by omega,pow_zero,empty_base he]
  simp

lemma extra_factors {A W : Side} (e : Narrow A B W V h p)
    (hg : mark (movingSide B V h) p=0) :
    let Q := ∏ q ∈ remaining B V h p, lin q^((profile B).count q)
    let U := ∏ q ∈ remaining B V h p, lin q^((profile B).count q-h)
    let R := lin p^((profile B).count p)*base (extra B V h p)
    base (profile B)=Q*R ∧ unusedPolynomial B V h=U*R := by
  dsimp only
  rw [larger_base B V h p,e.residual_formula,hg,mul_zero,Nat.sub_zero]
  constructor <;> ring

end D7.RowRec
