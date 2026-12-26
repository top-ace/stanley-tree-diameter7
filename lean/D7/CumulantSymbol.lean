import D7.CentralMachine
import D7.CumulantIndependent

/-! # The top w-coefficient of a selected branch in the exact model -/
noncomputable section
open Polynomial
namespace D7.Symbol
open Pole Trunk

abbrev Poly := Polynomial Laurent
abbrev Dual := Polynomial Poly

def model : Machine.Model Poly where
  u := -X
  y i := C (y i)
  b i := C (b i)
  inv i _ := by rw [←map_mul,yb,map_one]

def Head (p : Poly) (n : ℕ) (x : Laurent) := p.natDegree≤n ∧ p.coeff n=x

variable {p q : Poly} {a u : Laurent} {m n : ℕ}

lemma Head.mul (f : Head p m a) (g : Head q n u) : Head (p*q) (m+n) (a*u) := by
  refine ⟨(natDegree_mul_le).trans (Nat.add_le_add f.1 g.1),?_⟩
  rw [coeff_mul_add_eq_of_natDegree_le f.1 g.1,f.2,g.2]

lemma Head.add (f : Head p n a) (g : Head q n u) : Head (p+q) n (a+u) :=
  ⟨natDegree_add_le _ _ |>.trans (max_le f.1 g.1),by rw [coeff_add,f.2,g.2]⟩

lemma Head.sub (f : Head p n a) (g : Head q n u) : Head (p-q) n (a-u) :=
  ⟨natDegree_sub_le _ _ |>.trans (max_le f.1 g.1),by rw [coeff_sub,f.2,g.2]⟩

lemma Head.next (f : Head p n a) : Head p (n+1) 0 :=
  ⟨Nat.le_succ_of_le f.1,coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le f.1)⟩

lemma Head.scale (f : Head p n a) (v : Laurent) : Head (C v*p) n (v*a) :=
  ⟨(natDegree_C_mul_le _ _).trans f.1,by rw [coeff_C_mul,f.2]⟩

lemma Head.shift (f : Head p n a) : Head (X*p) (n+1) a := by
  simpa [add_comm 1 n] using (Head.mul (p:=X) (m:=1) (a:=1) (by simp [Head]) f)

lemma head_C (x : Laurent) : Head (C x) 0 x := by simp [Head]

lemma head_sum {α : Type} (n : ℕ) {S : Multiset α} {f : α → Poly} {g : α → Laurent}
    (h : ∀ i∈S, Head (f i) n (g i)) : Head (S.map f).sum n (S.map g).sum := by
  induction S using Multiset.induction_on with
  | empty => simp [Head]
  | cons i S ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons]
    exact (h i (Multiset.mem_cons_self ..)).add (ih fun _ k => h _ (Multiset.mem_cons_of_mem k))

def response (h d : ℕ) (L : Row) := Hub.psi model.y
  (X^d*(Machine.root model h*(L.map (Machine.terminal model)).prod))

lemma response_nil (h d : ℕ) (hp : 0<h) : response h d 0=C (b h*y (h+d)) := by
  rw [response,Multiset.map_zero,Multiset.prod_zero,mul_one,Machine.root,
    mul_left_comm,←pow_add,Hub.scalar,Hub.psi,Hub.phi_power _ _ _ (by omega),add_comm d h]
  simp [model]

lemma response_step (h d i : ℕ) (L : Row) :
    response h d (i ::ₘ L)=C (b i)*(response h (d+i+1) L + X*response h (d+i) L) := by
  unfold response
  rw [Multiset.map_cons,Multiset.prod_cons]
  have t : Machine.terminal model i = (X + C X) * (C (C (b i))*X^i) := by
    rw [Machine.terminal,Machine.root,Hub.edgeVar]
    simp [model]
  rw [t,←Hub.scalar (Hub.psi model.y) X,←map_add,←Hub.scalar]
  apply congrArg (Hub.psi model.y)
  rw [pow_succ,pow_add]
  ring

lemma response_head (h : ℕ) (hp : 0<h) (d : ℕ) (L : Row) :
    Head (response h d L) L.card (b h * (L.map b).prod*y (h+L.sum+d)) := by
  induction L using Multiset.induction_on generalizing d with
  | empty =>
    rw [response_nil _ _ hp]
    simpa using head_C (b h*y (h+d))
  | cons i L ih =>
    have e := ((ih (d+i+1)).next.add (ih (d+i)).shift).scale (b i)
    rw [response_step,Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,Multiset.card_cons]
    rw [show h+(i+L.sum)+d=h+L.sum+(d+i) by omega,
      show b h*(b i*(L.map b).prod)*y (h+L.sum+(d+i))=
        b i*(0+b h*(L.map b).prod*y (h+L.sum+(d+i))) by ring]
    exact e

def A (h : ℕ) := FD.top (Machine.cut model h)
def D (h : ℕ) := Machine.cumulant model h

lemma cut_head (h : ℕ) (hp : 0<h) (L : Row) : Head (A h L) L.card (block h L) := by
  rw [A,Machine.cut_top,Machine.index,max_eq_left hp,block_eq]
  simpa only [response,pow_zero,one_mul,add_zero] using response_head h hp 0 L

lemma cut_zero (h : ℕ) : A h 0=1 := by
  rw [A,FD.top,FD.empty,Multiset.card_zero,PowerSeries.coeff_zero_eq_constantCoeff,
    Machine.cut_unit model h 0]

end D7.Symbol
