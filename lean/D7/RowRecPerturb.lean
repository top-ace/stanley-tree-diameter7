import D7.RowRec

/-!
# From the actual positive-head polynomial to the last-slot test

At a uniform specialization the head disappears, so one may index both
families by the same finite type and pair the sizes, including repeats.
The largest head slot of the second family then moves only its monic term.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R : Type*} [CommRing R]

lemma form_const (r : R) (c : Row) :
    form (fun _ => r) c = (c.card:R)*r := by
  change (c.map (Function.const ℕ r)).sum = _
  rw [Multiset.map_const,Multiset.sum_replicate,nsmul_eq_mul]

lemma sizes {h j : ℕ} {A B : Side}
    (eq : F h (fun _ => (1:Poly)) A = F j (fun _ => 1) B) :
    A.map Multiset.card = B.map Multiset.card := by
  have e : F h (fun _ => (1:Poly)) B = F j (fun _ => 1) B := by
    rw [F,F,uniform,uniform]
  rw [←e,F_iff] at eq
  apply Multiset.map_injective (f:=Nat.cast (R:=Poly)) Nat.cast_injective
  simp only [Multiset.map_map,Function.comp_def]
  simpa only [show form (fun _ => (1:Poly)) = (fun c => (c.card:Poly)) from
    funext (fun c => by rw [form_const,mul_one])] using eq

lemma paired {A B : Side} (eq : A.map Multiset.card = B.map Multiset.card) :
    ∃ (n : ℕ) (f g : Fin n → Row), A = ↑(List.ofFn f) ∧ B = ↑(List.ofFn g) ∧
      ∀ i, (f i).card=(g i).card := by
  rw [←Multiset.rel_eq,Multiset.rel_map_left,Multiset.rel_map_right] at eq
  induction eq with
  | zero => exact ⟨0,Fin.elim0,Fin.elim0,by simp,by simp,fun i => Fin.elim0 i⟩
  | @cons a b A B e _ ih =>
    obtain ⟨n,f,g,rfl,rfl,h⟩ := ih
    refine ⟨n+1,Fin.cons a f,Fin.cons b g,?_,?_,?_⟩
    · rw [List.ofFn_cons]; rfl
    · rw [List.ofFn_cons]; rfl
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using e
      | succ i => simpa only [Fin.cons_succ] using h i

lemma full_degree [Nontrivial R] (x : ℕ → R) (A : Side) :
    (full x A).natDegree = A.card := by
  rw [full,product_degree,Multiset.card_map]

lemma eval_rising (x : ℕ → R) (u : R) (h n : ℕ) :
    eval u (rising x h n) = ∏ i ∈ Finset.range n, (u + x (h+i)) := by
  simp [rising,eval_prod]

lemma eval_F_top [Nontrivial R] (x : ℕ → R) (u : R) (h : ℕ) (A : Side)
    (low : ∀ n, n<A.card → eval u (rising x h n)=1) :
    eval u (F h x A) - eval 1 (full x A) = eval u (rising x h A.card)-1 := by
  have mon : (full x A).Monic := product_monic _
  have hm := natDegree_mem_support_of_ne_zero mon.ne_zero
  have hc := mon.coeff_natDegree
  rw [full_degree] at hm hc
  rw [F,transform_apply,eval_sum,eval_eq_sum (x:=1),sum_def,sum_def,
    ←Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem _ hm]
  · rw [eval_mul,eval_C,hc,one_mul,one_pow,one_mul]
  · intro i hi hn
    have hle := le_natDegree_of_mem_supp _ hi
    rw [full_degree] at hle
    rw [eval_mul,eval_C,low i (lt_of_le_of_ne hle hn),one_pow,sub_self]

def bump (m : ℕ) (r : Poly) (i : ℕ) : Poly := if i=m then r+X else r

lemma bump_form (m : ℕ) (r : Poly) (c : Row) :
    form (bump m r) c = C (c.card:ℚ)*r + C (c.count m:ℚ)*X := by
  induction c using Multiset.induction_on with
  | empty => simp [form]
  | cons i c ih =>
    rw [form,Multiset.map_cons,Multiset.sum_cons,←form,ih,Multiset.card_cons,
      Multiset.count_cons]
    by_cases he : i=m
    · simp [bump,he]; ring
    · simp [bump,he,Ne.symm he]; ring

lemma unperturbed (m : ℕ) (r : Poly) (h n : ℕ) (hn : h+n ≤ m) :
    eval (1-r) (rising (bump m r) h n) = 1 := by
  rw [eval_rising]
  apply Finset.prod_eq_one
  intro i hi
  have hit := Finset.mem_range.mp hi
  rw [bump,ite_eq_right (by omega : h+i≠m),sub_add_cancel]

lemma last_slot (h : ℕ) (r : Poly) (n : ℕ) :
    eval (1-r) (rising (bump (h+n) r) h (n+1)) = 1+X := by
  rw [eval_rising,Finset.prod_range_succ,←eval_rising,unperturbed _ _ _ _ le_rfl]
  simp [bump,←add_assoc]

lemma perturb_eval {n : ℕ} (m : ℕ) (r : Poly) (f : Fin n → Row) :
    eval 1 (full (bump m r) ↑(List.ofFn f)) =
      ∏ i, Head.factor (fun i => ((f i).card : ℚ)) (fun i => ((f i).count m : ℚ)) r i := by
  rw [full,product,eval_multiset_prod]
  simp only [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  simp [Head.factor,bump_form,add_assoc]

theorem larger_head {h j n : ℕ} (lt : h<j) (hn : 3≤n) (f g : Fin n → Row)
    (pos : ∀ i, 0<(f i).card) (pair : ∀ i, (f i).card=(g i).card)
    (eq : ∀ x : ℕ → Poly, F h x ↑(List.ofFn f) = F j x ↑(List.ofFn g)) : False := by
  let m := j+(n-1)
  apply Head.three_or_more (fun i => ((f i).card : ℚ))
    (fun i => ((f i).count m : ℚ)) (fun i => ((g i).count m : ℚ))
    hn (fun i => Nat.cast_ne_zero.mpr (pos i).ne')
  intro r
  have hA : (↑(List.ofFn f) : Side).card = n := by simp
  have hB : (↑(List.ofFn g) : Side).card = n := by simp
  have eA := eval_F_top (bump m r) (1-r) h ↑(List.ofFn f)
    (fun k hk => unperturbed _ _ _ _ (by unfold m; omega))
  have eB := eval_F_top (bump m r) (1-r) j ↑(List.ofFn g)
    (fun k hk => unperturbed _ _ _ _ (by unfold m; omega))
  have top : eval (1-r) (rising (bump m r) j n) = 1+X := by
    convert last_slot j r (n-1) using 2
    congr 1
    omega
  rw [eq,hA,unperturbed _ _ _ _ (by unfold m; omega),perturb_eval] at eA
  rw [hB,top,perturb_eval,show (fun i => ((g i).card:ℚ)) =
    (fun i => ((f i).card:ℚ)) from funext (fun i => by rw [pair])] at eB
  linear_combination eB-eA

end D7.RowRec
