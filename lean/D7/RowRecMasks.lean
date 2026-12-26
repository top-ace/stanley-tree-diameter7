import D7.RowRecTensor

/-!
# Lifting coordinate moments to arbitrary coefficient rings

The finite set S need only cover the labels used by the sides. Its
unused entries contribute zero. This allows one common set of indices
for all four lists, including repetitions of a label in one row.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def Covers (W : Side) (S : Finset ℕ) := ∀ c∈W, ∀ i∈c, i∈S

lemma cover_self (W : Side) : Covers W W.sum.toFinset := by
  intro c hc i hi
  obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem hc
  rw [Multiset.sum_cons]
  exact Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hi))

lemma Covers.tail {W : Side} {c : Row} {S : Finset ℕ} (h : Covers (c ::ₘ W) S) : Covers W S :=
  fun d hd => h d (Multiset.mem_cons_of_mem hd)

lemma Covers.add {A B : Side} {S : Finset ℕ} (a : Covers A S) (b : Covers B S) :
    Covers (A+B) S := fun c hc => (Multiset.mem_add.mp hc).elim (a c) (b c)

lemma Covers.enlarge {W : Side} {S T : Finset ℕ} (h : Covers W S) (sub : S⊆T) : Covers W T :=
  fun c hc i hi => sub (h c hc i hi)

variable {R : Type} [CommRing R]

def mass (W : Side) (f : Row → R) := (W.map f).sum

lemma mass_cons (W : Side) (c : Row) (f : Row → R) :
    mass (c ::ₘ W) f=f c+mass W f := by simp [mass]

lemma mass_congr {W : Side} {f g : Row → R} (h : ∀ c∈W, f c=g c) :
    mass W f=mass W g := congrArg Multiset.sum (Multiset.map_congr rfl h)

lemma mass_sum {I : Type} (W : Side) (S : Finset I) (f : Row → I → R) :
    mass W (fun c => ∑ i∈S, f c i)=∑ i∈S, mass W (fun c => f c i) := by
  induction W using Multiset.induction_on with
  | empty => simp [mass]
  | cons c W ih =>
    simp only [mass_cons,ih,Finset.sum_add_distrib]

lemma mass_scale (W : Side) (a : R) (f : Row → R) :
    mass W (fun c => a*f c)=a*mass W f := Multiset.sum_map_mul_left

lemma mass_sub (W : Side) (f g : Row → R) :
    mass W (fun c => f c-g c)=mass W f-mass W g := Multiset.sum_map_sub

lemma mass_add (W : Side) (f g : Row → R) :
    mass W (fun c => f c+g c)=mass W f+mass W g := Multiset.sum_map_add

lemma form_sum_finite (c : Row) (S : Finset ℕ) (hs : ∀ i∈c, i∈S) (z : ℕ → R) :
    form z c=∑ i∈S, (c.count i:R)*z i := by
  induction c using Multiset.induction_on with
  | empty => simp [form]
  | cons a c ih =>
    have ha := hs a (Multiset.mem_cons_self ..)
    rw [form,Multiset.map_cons,Multiset.sum_cons,←form,
      ih (fun i hi => hs i (Multiset.mem_cons_of_mem hi))]
    simp only [Multiset.count_cons,Nat.cast_add,apply_ite Nat.cast,Nat.cast_one,
      Nat.cast_zero,add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',
      ite_eq_left ha,add_comm]

variable [Algebra ℚ R]

def mask (W : Side) (I : Row) (z : ℕ → R) (k : ℕ) :=
  mass W (fun c => algebraMap ℚ R (atom c I)*form z c^k)

lemma mask_zero (W : Side) (I : Row) (z : ℕ → R) :
    mask W I z 0=algebraMap ℚ R (table W I) := by
  simp [mask,mass,table,map_multiset_sum,Multiset.map_map]

lemma atom_next (i : ℕ) (c I : Row) :
    algebraMap ℚ R (atom c (i ::ₘ I))=(c.count i:R)*algebraMap ℚ R (atom c I) := by
  rw [atom_cons,col,map_mul,map_natCast]

lemma mask_step {W : Side} {S : Finset ℕ} (hw : Covers W S) (I : Row) (z : ℕ → R) (k : ℕ) :
    mask W I z (k+1)=∑ i∈S, z i*mask W (i ::ₘ I) z k := by
  unfold mask
  simp only [←mass_scale]
  rw [←mass_sum]
  apply mass_congr
  intro c hc
  rw [pow_succ,form_sum_finite c S (hw c hc) z,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [atom_next]
  ring

theorem Agree.mask_eq {W U : Side} {m : ℕ} {S : Finset ℕ} (h : Agree W U m)
    (hw : Covers W S) (hu : Covers U S) (I : Row) (z : ℕ → R) (k : ℕ) (lt : I.card+k<m) :
    mask W I z k=mask U I z k := by
  induction k generalizing I with
  | zero => rw [mask_zero,mask_zero,h _ (by omega)]
  | succ k ih =>
    rw [mask_step hw,mask_step hu]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih _ (by rw [Multiset.card_cons]; omega)]

end D7.RowRec
