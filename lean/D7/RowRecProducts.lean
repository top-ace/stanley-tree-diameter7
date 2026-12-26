import D7.RowRecFormal

/-!
# Products and the truncated operator on bivariate jets

Write Before k P for equality to zero through order k-1 in the inner
variable. All products below are genuine polynomials in t and v.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def Before (k : ℕ) (P : Bi) : Prop := ∀ i, i<k → jet i P=0

lemma jet_add (k : ℕ) (P Q : Bi) : jet k (P+Q)=jet k P+jet k Q := by
  ext n
  simp only [jet_coeff,coeff_add]

lemma jet_one (P : Bi) : jet 0 P = P.map (evalRingHom 0) := by
  ext n
  rw [jet_coeff,coeff_map,coeff_zero_eq_eval_zero]
  rfl

lemma jet_mul (k : ℕ) (P Q : Bi) :
    jet k (P*Q) = ∑ i ∈ Finset.range (k+1), jet i P * jet (k-i) Q := by
  apply Polynomial.funext
  intro v
  rw [jet_eval,eval_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (eval (C v) P).coeff i * (eval (C v) Q).coeff j),eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul,jet_eval,jet_eval]

lemma jet_mul_lt {k j l : ℕ} {P Q : Bi} (hp : Before j P) (hq : Before l Q)
    (lt : k<j+l) : jet k (P*Q)=0 := by
  rw [jet_mul]
  apply Finset.sum_eq_zero
  intro i hi
  have le := Finset.mem_range.mp hi
  rcases lt_or_ge i j with h|h
  · rw [hp i h,zero_mul]
  · rw [hq (k-i) (by omega),mul_zero]

lemma jet_mul_eq {j l : ℕ} {P Q : Bi} (hp : Before j P) (hq : Before l Q) :
    jet (j+l) (P*Q) = jet j P*jet l Q := by
  rw [jet_mul,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega)),
    Nat.add_sub_cancel_left]
  intro i hi ne
  have le := Finset.mem_range.mp hi
  rcases lt_or_gt_of_ne ne with h|h
  · rw [hp i h,zero_mul]
  · rw [hq (j+l-i) (by omega),mul_zero]

lemma jet_start {k : ℕ} {P Q : Bi} (hq : Before k Q) :
    jet k (P*Q)=jet 0 P*jet k Q := by
  simpa using jet_mul_eq (P:=P) (j:=0) (fun _ e => by omega) hq

def trim (z : ℕ → ℚ) (P : Bi) := transform (displacement z) 1 P.divX

lemma trim_sub (z : ℕ → ℚ) (P Q : Bi) : trim z (P-Q) = trim z P - trim z Q := by
  rw [trim,trim,trim,div_sub,map_sub]

lemma trim_add (z : ℕ → ℚ) (P Q : Bi) : trim z (P+Q) = trim z P + trim z Q := by
  rw [trim,trim,trim,divX_add,map_add]

lemma trim_first (z : ℕ → ℚ) {k : ℕ} {P : Bi} (low : Before k P) :
    jet k (trim z P)=(jet k P).divX := by
  rw [trim,←jet_div]
  apply first_transform
  intro i hi
  rw [jet_div,low i hi,divX_zero]

lemma trim_before (z : ℕ → ℚ) {k : ℕ} {P : Bi} (low : Before k P) : Before k (trim z P) := by
  intro i hi
  rw [trim_first z (show Before i P from fun j hj => low j (hj.trans hi)),low i hi,divX_zero]

def input (z : ℕ → ℚ) (A : Side) : Bi := full (direction z) A

lemma jet_base (z : ℕ → ℚ) (A : Side) : jet 0 (input z A)=base (profile A) := by
  apply regular_ext (profile A)
  intro v hv
  rw [input,eval_jet z A v hv,elementary_zero,mul_one]

lemma trim_base (z : ℕ → ℚ) (A : Side) :
    jet 0 (trim z (input z A))=(base (profile A)).divX := by
  rw [trim_first z (show Before 0 (input z A) from fun _ e => by omega),jet_base]

lemma trim_G (z : ℕ → ℚ) (A : Side) :
    trim z (input z A)=(G (direction z) A).comp (X-1) := by
  rw [G,translate_transform]; rfl

lemma trim_product {A B U V : Side} (z : ℕ → ℚ)
    (eq : G labels A * G labels B = G labels U * G labels V) :
    trim z (input z A)*trim z (input z B) = trim z (input z U)*trim z (input z V) := by
  have he := congrArg (Polynomial.map (atLabels (direction z))) eq
  simp only [Polynomial.map_mul,labels_G] at he
  rw [trim_G,trim_G,trim_G,trim_G,←mul_comp,←mul_comp,he]

lemma input_add (z : ℕ → ℚ) (A B : Side) :
    input z (A+B)=input z A*input z B := by
  rw [input,input,input,full,full,full,Multiset.map_add,product_add]

lemma base_add (L M : Multiset ℕ) : base (L+M)=base L*base M := by
  rw [base,base,base,Multiset.map_add,product_add]

lemma profile_add (A B : Side) : profile (A+B) = profile A+profile B := by
  simp [profile]

lemma profile_card (A : Side) : (profile A).card=A.card := Multiset.card_map _ _

lemma base_monic (L : Multiset ℕ) : (base L).Monic := product_monic _

lemma base_degree (L : Multiset ℕ) : (base L).natDegree=L.card := by
  rw [base,product_degree,Multiset.card_map]

lemma base_trim_ne {L : Multiset ℕ} (pos : 0<L.card) : (base L).divX≠0 := by
  intro hz
  have he := divX_mul_X_add (base L)
  rw [hz,zero_mul,zero_add] at he
  have hd := congrArg natDegree he
  rw [natDegree_C,base_degree] at hd
  omega

end D7.RowRec
