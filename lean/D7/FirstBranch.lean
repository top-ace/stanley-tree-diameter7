import D7.StarCharge
import D7.RowRec

/-!
# Reading the leading branch terms

Specializing t to zero leaves a positive branch as a scalar. For a zero
branch the divided difference contributes one summand for every occurrence
of a terminal, even if several have the same label.
-/

noncomputable section
open Polynomial
namespace D7.Hub
open Trunk

variable {R S : Type} [CommRing R] [CommRing S]
  (t u : R) (y : ℕ → R) (σ : R →+* S) (ht : σ t=0)

lemma map_base (c : Row) : σ (base y c)=base (σ ∘ y) c := by
  simp [base,map_multiset_prod]

include ht in
lemma base_term (c : Row) : (bundle t u y c).map σ=C (base (σ ∘ y) c) := by
  rw [expand_row]
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C,ht,map_zero,zero_mul,add_zero,map_base]

def Follows (a : S) (y x : ℕ → S) :=
  ∀ i, 0 < i → y (i+1)=(a + x i)*y i

lemma psi_shift (a : S) (z x : ℕ → S) (rule : Follows a z x) {i : ℕ} (hi : 0 < i) :
    psi z (shifted a i)=z i * x i := by
  rw [shifted,edgeVar,sub_mul,←pow_succ',psi,map_sub,scalar,phi_power _ _ _ (Nat.succ_ne_zero i),
    phi_power _ _ _ hi.ne',rule i hi]
  ring

variable (x : ℕ → S) (rule : Follows (σ u) (σ ∘ y) x)

include ht rule in
lemma quotient_at (l : List ℕ) (hp : ∀ i ∈ l, 0 < i) :
    σ (phi t u y (quotient t u y l)) =
    base (σ ∘ y) (↑l) * RowRec.form x (↑l) := by
  induction l with
  | nil => simp [quotient,RowRec.form]
  | cons i l ih =>
    have h := hp i (List.mem_cons_self ..)
    have hh := ih (fun j hj => hp j (List.mem_cons_of_mem i hj))
    have e : (shifted u i).map σ=shifted (σ u) i := by simp [shifted,edgeVar]
    rw [quotient,map_add,scalar,_root_.map_add,_root_.map_mul σ,hh,
      kill_t t u y σ ht,Polynomial.map_mul,e,base_term _ _ _ _ ht,mul_comm _ (C _),scalar,
      psi_shift _ _ _ rule h]
    rw [show (↑(i::l) : Row)=i ::ₘ ↑l from rfl,base_cons,RowRec.form,RowRec.form,Multiset.map_cons,
      Multiset.sum_cons,←RowRec.form]
    simp only [Function.comp_apply]
    ring

include ht rule in
lemma remainder_at (b : Limb) : σ (phi t u y (remainder t u y (row b))) =
    base (σ ∘ y) (row b) * RowRec.form x (row b) := by
  simpa only [remainder,Multiset.coe_toList] using
    quotient_at t u y σ ht x rule (row b).toList
      (fun i hi => row_pos b i (Multiset.mem_toList.mp hi))

def leadBranch (x : ℕ → S) (b : Limb) : S[X] :=
  if label b=0 then X+C (RowRec.form x (row b)) else 1

include ht rule in
lemma factor_at (b : Limb) :
    (attached t u y (tag b)).map σ = C (localMass (σ ∘ y) b) * leadBranch x b := by
  unfold attached leadBranch localMass rate
  by_cases h : label b=0
  · rw [ite_eq_left (show (tag b).1=0 from h),ite_eq_left h,ite_eq_left h]
    change (C (u*base y (row b)+phi t u y (remainder t u y (row b)))+edgeVar u*bundle t u y (row b)).map σ=_
    rw [Polynomial.map_add,
      Polynomial.map_C,Polynomial.map_mul,base_term _ _ _ _ ht,
      _root_.map_add,_root_.map_mul,map_base,remainder_at t u y σ ht x rule]
    simp only [edgeVar,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X,
      _root_.map_add,_root_.map_mul,one_mul]
    ring
  rw [ite_eq_right (show (tag b).1≠0 from h),ite_eq_right h,ite_eq_right h,Polynomial.map_add,
    Polynomial.map_C,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,ht,map_zero,
    zero_mul,zero_mul,add_zero,mul_one,kill_t t u y σ ht]
  change C (psi (σ ∘ y) ((X^label b * bundle t u y (row b)).map σ))=_
  rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,base_term _ _ _ _ ht,
    mul_comm _ (C _),scalar,psi,phi_power _ _ _ h,mul_comm]

lemma factor_empty (z : ℕ → S) : localMass z 0=1 := by
  simp [localMass,label,rate,nil_row,base]

def peak (x : ℕ → S) (s : Side) := X^(leaves s) * RowRec.full x (zeroRows s)

lemma peaks_cons (x : ℕ → S) (b : Limb) (s : Side) :
    peak x (b ::ₘ s)=leadBranch x b * peak x s := by
  have h : b≠0 → label b=0 → row b≠0 := by
    intro hb hl hr
    exact hb (tag_injective ((show tag b=(0,0) from Prod.ext hl hr).trans tag_nil.symm))
  by_cases hb : b=0
  · subst b
    simp [leadBranch,peak,leaves,nil_row,label,RowRec.form,pow_succ',children,zeroRows,mul_assoc]
  have hl : leaves (b ::ₘ s)=leaves s := by simp [leaves,Ne.symm hb]
  by_cases he : label b=0
  · simp [peak,leadBranch,he,hl,zeroRows,children,h hb he,RowRec.full,RowRec.product,mul_left_comm]
  by_cases hr : row b=0 <;> simp [peak,leadBranch,he,hl,zeroRows,children,hr]

lemma product_peak (x : ℕ → S) (s : Side) :
    (s.map (leadBranch x)).prod=peak x s := by
  induction s using Multiset.induction_on with
  | empty => simp [peak,leaves,zeroRows,children,RowRec.full,RowRec.product]
  | cons b s ih => rw [Multiset.map_cons,Multiset.prod_cons,peaks_cons,ih]

include ht rule in
theorem arm_at (s : Side) :
    (arm t u y s).map σ=C (unheaded (σ ∘ y) s)*peak x s := by
  change mapRingHom σ (arm t u y s)=_
  simp only [arm,map_multiset_prod,Multiset.map_map,Function.comp_def,coe_mapRingHom,
    factor_at t u y σ ht x rule,Multiset.prod_map_mul,product_peak,unheaded]

end D7.Hub
