import D7.StateSeeds

/-!
# A polynomial response of every positive child

Use v = 2(1+T)^L and divide the terminal product by its nonzero
value at T=0. The two parent states differ by an extra factor
(1+T)^L on the selected term. Within a common size this will be
realized by a change of the independent Y coordinate.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def stretchV (L : ℕ) : Uni := C 2 * (1+X)^L
def sampleZ : Uni := C 3
def terminalUnit (c : Row) : ℚ := terminalProd 2 3 c
def terminalRatio (L : ℕ) (c : Row) :=
  C (terminalUnit c)⁻¹ * terminalProd (stretchV L) sampleZ c
def mark (L : ℕ) (j : Tag) := C (seed j.1) * terminalRatio L j.2
def liftT : Uni →+* Bi := mapRingHom C
def amplitude (L : ℕ) (b : Bool) : Uni := if b then (1+X)^L else 1
def response (L : ℕ) (b : Bool) (j : Tag) :=
  1 + C (X^j.2.card) * liftT (amplitude L b * mark L j)
def responseProd (L : ℕ) (b : Bool) (l : Multiset Tag) := (l.map (response L b)).prod

lemma unit_positive (c : Row) : 0 < terminalUnit c :=
  rational_prod_pos _ _ fun _ _ => by positivity

lemma terminal_eval_at (v : Uni) (r : ℚ) (c : Row) :
    eval r (terminalProd v sampleZ c) = terminalProd (eval r v) 3 c := by
  simp [terminalProd,sampleZ,eval_multiset_prod,Multiset.map_map,eval_mul]

lemma ratio_at_zero (L : ℕ) (c : Row) : eval 0 (terminalRatio L c) = 1 := by
  have h : eval 0 (stretchV L) = 2 := by simp [stretchV,eval_mul,eval_pow]
  rw [terminalRatio,eval_mul,eval_C,terminal_eval_at,h]
  exact inv_mul_cancel₀ (unit_positive _).ne'

lemma mark_zero (L : ℕ) (j : Tag) : eval 0 (mark L j) = seed j.1 := by
  rw [mark,eval_mul,eval_C,ratio_at_zero,mul_one]

lemma lift_zero (f : Uni) : eval 0 (liftT f) = C (eval 0 f) := by
  change eval 0 (f.map C) = _
  rw [←coeff_zero_eq_eval_zero,coeff_map,coeff_zero_eq_eval_zero]

lemma amplitude_zero (L : ℕ) (b : Bool) : eval 0 (amplitude L b) = 1 := by
  cases b <;> simp [amplitude,eval_pow]

lemma response_zero (L : ℕ) (b : Bool) (j : Tag) :
    eval 0 (response L b j) = block (childType j) := by
  rw [response,eval_add,eval_one,eval_mul,eval_C,lift_zero,eval_mul,
    amplitude_zero,mark_zero,one_mul,block,childType]
  rw [mul_comm (X^j.2.card)]

lemma response_bounded (L : ℕ) (b : Bool) {j : Tag} (hj : 0 < j.2.card) :
    bounded (response L b j) := by
  have hn : 0 < (childType j).1 := hj
  constructor
  · intro i
    rw [response_zero,block_degree _ hn,response,coeff_add,coeff_C_mul]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp only [coeff_one]
      split <;> simp
    change (X^j.2.card * ((amplitude L b * mark L j).map C).coeff i).natDegree ≤ j.2.card
    rw [coeff_map]
    exact natDegree_mul_le.trans (by rw [natDegree_X_pow,natDegree_C,add_zero])
  simp [response,collapse,Polynomial.map_add,Polynomial.map_mul,hj.ne']

lemma bounded_resp (L : ℕ) (b : Bool) {l : Multiset Tag} (h : ∀ j ∈ l, 0 < j.2.card) :
    bounded (responseProd L b l) := by
  induction l using Multiset.induction_on with
  | empty =>
    rw [responseProd,Multiset.map_zero,Multiset.prod_zero]
    exact bounded_one
  | cons p l ih =>
    rw [responseProd,Multiset.map_cons,Multiset.prod_cons]
    exact (response_bounded L b (h p (Multiset.mem_cons_self _ _))).mul
      (ih fun j hj => h j (Multiset.mem_cons_of_mem hj))

lemma response_base (L : ℕ) (b : Bool) (l : Multiset Tag) :
    eval 0 (responseProd L b l) = ((l.map childType).map block).prod := by
  simp [responseProd,eval_multiset_prod,Multiset.map_map,response_zero]

lemma response_append (L : ℕ) (b : Bool) (k l : Multiset Tag) :
    responseProd L b (k+l) = responseProd L b k * responseProd L b l := by
  simp [responseProd]

end D7.State

