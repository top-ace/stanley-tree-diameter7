import D7.PositiveIncidence
import D7.SeriesJoin
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-! # Laurent exponents of unmarked cumulant blocks -/
noncomputable section
open scoped Classical
namespace D7.Pole
open Trunk

abbrev Vector := ℕ → ℤ
abbrev Laurent := AddMonoidAlgebra ℚ Vector

def unit (v : Vector) : Laurent := AddMonoidAlgebra.single v 1
def basis (i : ℕ) : Vector := fun k => if k=i then 1 else 0
def y (i : ℕ) := unit (basis i)
def b (i : ℕ) := unit (-basis i)
def valid (s : Row) := ∀ i ∈ s, 0 < i

lemma plus (a b : Vector) : unit a*unit b=unit (a+b) := by
  rw [unit,unit,AddMonoidAlgebra.single_mul_single,unit,mul_one]

lemma unit_zero : unit 0=1 := AddMonoidAlgebra.one_def.symm
lemma yb (i : ℕ) : y i*b i=1 := by rw [y,b,plus,add_neg_cancel,unit_zero]

def observe (f : Vector → ℚ) : Laurent →+ ℚ where
  toFun p := Finsupp.linearCombination ℚ f p.coeff
  map_zero' := by simp
  map_add' p q := by simp

lemma see (f : Vector → ℚ) (v : Vector) : observe f (unit v)=f v := by
  change Finsupp.linearCombination ℚ f (unit v).coeff=f v
  rw [unit,AddMonoidAlgebra.coeff_single,Finsupp.linearCombination_single,one_smul]

lemma char0 : CharZero Laurent := by
  have o : observe (fun _ => 1) 1=1 := by rw [←unit_zero,see]
  constructor
  intro m n e
  have q := congrArg (observe (fun _ => 1)) e
  rw [←nsmul_one,←nsmul_one (A:=Laurent) n,map_nsmul,map_nsmul,o] at q
  simpa using q

def expo (h : ℕ) (L P : Row) : Vector := fun k =>
  (((P.map (h+·)).count k):ℤ)-(if k=h then (P.card:ℤ) else 0)-(L.count k:ℤ)
def term (h : ℕ) (L P : Row) := unit (expo h L P)
def block (h : ℕ) (L : Row) := term h L {L.sum}
def single (h : ℕ) (L : Row) := term h L L

lemma exp_add (h : ℕ) (A B P Q : Row) :
    expo h (A+B) (P+Q)=expo h A P+expo h B Q := by
  funext k
  simp only [expo,Multiset.map_add,Multiset.count_add,Multiset.card_add,Pi.add_apply]
  split <;> omega

lemma term_add (h : ℕ) (A B P Q : Row) :
    term h A P*term h B Q=term h (A+B) (P+Q) := by
  rw [term,term,term,plus,exp_add]

lemma block_term (h : ℕ) (A B P : Row) :
    block h A*term h B P=term h (A+B) (A.sum ::ₘ P) := by
  rw [block,term_add,Multiset.singleton_add]

lemma block_nil (h : ℕ) : block h 0=1 := by
  have e : expo h 0 {Multiset.sum (0 : Row)}=0 := by
    funext k
    simp [expo,Multiset.count_singleton]
  rw [block,term,e,unit_zero]

lemma block_eq (h : ℕ) (L : Row) :
    block h L = b h * (L.map b).prod * y (h+L.sum) := by
  have sum (r : Row) : (r.map b).prod=unit (fun i => -(r.count i:ℤ)) := by
    induction r using Multiset.induction_on with
    | empty => simp [unit_zero,show (fun _ : ℕ => (0:ℤ))=0 from rfl]
    | cons i r ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,ih,b,plus]
      apply congrArg unit
      funext k
      simp [basis,Multiset.count_cons]
  rw [block,term,sum,b,y,plus,plus]
  apply congrArg unit
  funext k
  simp [expo,basis,Multiset.count_singleton]
  split_ifs <;> omega

lemma top_root {P : Row} (h : ℕ) (L : Row) (hp : valid P) :
    expo h L P h=-(P.card:ℤ)-(L.count h:ℤ) := by
  have hx : h∉P.map (h+·) := by
    intro e
    obtain ⟨i,hi,he⟩ := Multiset.mem_map.mp e
    have := hp i hi
    omega
  simp [expo,Multiset.count_eq_zero.mpr hx]

lemma other_root (L P : Row) {h s : ℕ} (ne : h≠s) :
    -(L.count h:ℤ) ≤ expo s L P h := by
  rw [expo,ite_eq_right ne]
  omega

lemma valid_parts {A B L : Row} (h : valid L) (e : A+B=L) : valid A ∧ valid B := by
  subst L
  exact ⟨fun i hi => h i (Multiset.mem_add.mpr (Or.inl hi)),
    fun i hi => h i (Multiset.mem_add.mpr (Or.inr hi))⟩

lemma valid_sum {L : Row} (h : valid L) (ne : L≠0) : 0<L.sum := by
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero ne
  exact (h _ hi).trans_le (Multiset.le_sum_of_mem hi)

end D7.Pole
