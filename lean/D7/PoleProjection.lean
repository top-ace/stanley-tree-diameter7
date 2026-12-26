import D7.MarkedShift

/-! # Additive projection onto a prescribed power of a Laurent variable -/
noncomputable section
open scoped Classical
namespace D7.Pole
open Trunk Deck

def proj (h : ℕ) (n : ℤ) : Laurent →+ Laurent where
  toFun p := Finsupp.linearCombination ℚ (fun v : Vector => if v h=n then unit v else 0) p.coeff
  map_zero' := by simp
  map_add' p q := by simp

def atVec (v : Vector) : Laurent →+ ℚ where
  toFun p := p.coeff v
  map_zero' := by simp
  map_add' p q := by simp

lemma at_unit (v w : Vector) : atVec v (unit w)=if w=v then 1 else 0 := by
  change (unit w).coeff v=_
  rw [unit,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]

lemma proj_unit (h : ℕ) (n : ℤ) (v : Vector) : proj h n (unit v)=if v h=n then unit v else 0 := by
  change Finsupp.linearCombination ℚ (fun u : Vector => if u h=n then unit u else 0)
    (unit v).coeff=_
  rw [unit,AddMonoidAlgebra.coeff_single,Finsupp.linearCombination_single,one_smul]
  rfl

lemma proj_shift (h : ℕ) (n : ℤ) (v : Vector) (p : Laurent) :
    proj h n (unit v*p)=unit v*proj h (n-v h) p := by
  induction p using AddMonoidAlgebra.induction_on with
  | of w =>
    change proj h n (unit v*unit w)=unit v*proj h (n-v h) (unit w)
    rw [plus,proj_unit,proj_unit,Pi.add_apply]
    split_ifs with e t t
    · exact (plus v w).symm
    · omega
    · omega
    · exact (mul_zero _).symm
  | add a b ha hb => rw [mul_add,map_add,map_add,ha,hb,mul_add]
  | smul r a ha => rw [mul_smul_comm,map_rat_smul,map_rat_smul,ha,mul_smul_comm]

lemma proj_term (h r : ℕ) (n : ℤ) (L P : Row) :
    proj h n (term r L P)=if expo r L P h=n then term r L P else 0 := proj_unit _ _ _

lemma read_L {r : ℕ} {K : Row → Laurent} (k : Kernel r K) {L : Row}
    (v : valid L) (len : 2≤L.card) (q : Laurent →+ Laurent)
    (u : ∀ P, valid P → P.sum=L.sum → 1<P.card → P.card<L.card → q (term r L P)=0) :
    q (K L)=sign L.card • q (single r L) + L.card • q (block r L) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro w
  have z : Blind r L ((atVec w).comp q) := by
    intro P a b c d
    rw [AddMonoidHom.comp_apply,u P a b c d,map_zero]
  change atVec w (q (K L))=atVec w (sign L.card • q (single r L) + L.card • q (block r L))
  rw [map_add,map_rat_smul,map_nsmul,smul_eq_mul,nsmul_eq_mul]
  exact k.read v len z

lemma pos_single {L : Row} (v : valid L) (big : 0<L.card) : valid ({L.sum}:Row) := by
  intro i hi
  rw [Multiset.mem_singleton.mp hi]
  exact valid_sum v (Multiset.card_pos.mp big)

end D7.Pole
