import D7.RowRecDifferent
import D7.Uniform

/-!
# Reading a uniform factor without implicit power-series roots

For A B = U V, the product (A−U)(A−V) is divisible by A.
The first nonzero jets inherit this divisibility. A primitive root of
the specialized uniform factor detects each proper jet, so they cannot
both occur.
-/

noncomputable section
open Polynomial
namespace D7.Circle
open RowRec

lemma first_divides {A B U V : Bi} {j l : ℕ} (prod : A*B=U*V)
    (ne : jet 0 A≠0) (u : Before j (A-U)) (v : Before l (A-V)) :
    jet 0 A ∣ jet j (A-U) * jet l (A-V) := by
  let S := (A+B)-(U+V)
  have e : A*S=(A-U)*(A-V) := by
    unfold S
    linear_combination prod
  have low : Before (j+l) S := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro lt
      have b : Before i S := fun k hk => ih k hk (hk.trans lt)
      have h := congrArg (jet i) e
      rw [jet_start b,jet_mul_lt u v lt] at h
      exact (mul_eq_zero.mp h).resolve_left ne
  refine ⟨jet (j+l) S,?_⟩
  rw [←jet_mul_eq u v,←e,jet_start low]

def Probe (z : ℕ → ℚ) (A : Side) := trim z (input z A)
def Flat (A : Side) (m p : ℕ) := profile A=Multiset.replicate m p

lemma base_flat {A : Side} {m p : ℕ} (h : Flat A m p) :
    base (profile A)=lin p^m := by
  rw [h,base,Multiset.map_replicate,product,Multiset.map_replicate,Multiset.prod_replicate]
  rfl

lemma flat_card {A : Side} {m p : ℕ} (h : Flat A m p) : A.card=m := by
  rw [←profile_card,h,Multiset.card_replicate]

lemma col_flat {L : Multiset ℕ} {m p k : ℕ} (h : L=Multiset.replicate m p) (hm : 0<m)
    (f : ℕ → ℚ) : column L k f=C (f p)*lin p^(m-k) := by
  have ht : L.toFinset={p} := by
    ext i
    rw [Multiset.mem_toFinset,h,Multiset.mem_replicate,Finset.mem_singleton]
    simp [hm.ne',eq_comm]
  have he : others L p=0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro a ha
    obtain ⟨hl,hne⟩ := Multiset.mem_filter.mp ha
    rw [h,Multiset.mem_replicate] at hl
    exact hne hl.2
  rw [column,ht,Finset.sum_singleton,kernel,he,h,Multiset.count_replicate_self]
  simp [base,product]

lemma eval_eq (p n : ℕ) (v : ℂ) :
    aeval v ((lin p)^n).divX * v=(v+p)^n-(p:ℂ)^n := by
  have h := congrArg (aeval v) (divX_mul_X_add (lin p^n))
  have e : (lin p ^ n).coeff 0=(p:ℚ)^n := by simp [lin,coeff_zero_eq_eval_zero]
  rw [e,_root_.map_add,_root_.map_mul,aeval_X,aeval_C,_root_.map_pow (algebraMap ℚ ℂ),
    map_natCast,_root_.map_pow (aeval v),lin,_root_.map_add,aeval_X,aeval_C,map_natCast] at h
  exact eq_sub_of_add_eq h

lemma evaluate_col (p n : ℕ) (a : ℚ) (v : ℂ) :
    aeval v (C a * (lin p)^n).divX * v=(a:ℂ)*((v+p)^n-(p:ℂ)^n) := by
  have h := congrArg (aeval v) (divX_mul_X_add (C a * lin p^n))
  have e : (C a * lin p ^ n).coeff 0=a*(p:ℚ)^n := by simp [lin,coeff_zero_eq_eval_zero]
  have j : algebraMap ℚ ℂ a=(a:ℂ) := by exact_mod_cast map_ratCast (algebraMap ℚ ℂ) a
  rw [e,_root_.map_add,_root_.map_mul,aeval_X,aeval_C,_root_.map_mul,j,
    _root_.map_pow (algebraMap ℚ ℂ),map_natCast,_root_.map_mul (aeval v),aeval_C,j,
    _root_.map_pow (aeval v),lin,_root_.map_add,aeval_X,aeval_C,map_natCast] at h
  simp only [lin,map_natCast] at h ⊢
  linear_combination h

variable {A B U V : Side} {m p : ℕ} {z : ℕ → ℚ} {ζ : ℂ}

def point (p : ℕ) (ζ : ℂ) : ℂ := (p:ℂ)*(ζ-1)

lemma at_base (ha : Flat A m p) (hm : 2≤m) (hp : 0<p) (hz : IsPrimitiveRoot ζ m)
    (z : ℕ → ℚ) : aeval (point p ζ) (jet 0 (Probe z A))=0 := by
  have h : point p ζ≠0 := mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') (sub_ne_zero.mpr (hz.ne_one hm))
  rw [Probe,trim_base,base_flat ha]
  apply mul_right_cancel₀ h
  rw [eval_eq,show point p ζ+(p:ℂ)=p*ζ by unfold point; ring,mul_pow,hz.pow_eq_one]
  ring

lemma lead_column (ha : Flat A m p) (hm : 2≤m) (hp : 0<p) (hz : IsPrimitiveRoot ζ m)
    (hu : Flat U m p) {k : ℕ} (hk : k<m) (hf : First z A U k) :
    aeval (point p ζ) (jet k (Probe z A - Probe z U))≠0 := by
  have same : profile A=profile U := ha.trans hu.symm
  have he : column (profile A) k (entries z A U k)≠0 := actual_lead_ne same hf
  rw [col_flat ha (by omega)] at he
  have hn : entries z A U k p≠0 := by intro h; simp [h] at he
  rw [Probe,Probe,←trim_sub,trim_first _ (jet_before same hf.2.1),
      normalized_jet same hf.1 hf.2.1,col_flat ha (by omega)]
  intro h
  have e := evaluate_col p (m-k) (entries z A U k p) (point p ζ)
  rw [h,zero_mul,show point p ζ+(p:ℂ)=p*ζ by unfold point; ring,mul_pow,←mul_sub_one] at e
  have hk' := hf.1
  exact mul_ne_zero (Rat.cast_ne_zero.mpr hn) (mul_ne_zero (pow_ne_zero _
    (Nat.cast_ne_zero.mpr hp.ne')) (sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt
    (by omega) (by omega)))) e.symm

end D7.Circle
