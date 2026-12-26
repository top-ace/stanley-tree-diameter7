import D7.StateGap

/-!
# The third state of a possible replacement centre

The zero centre has precisely one positive child and no zero children.
Its direct terminals contribute the ordinary third-state factors. The
positive child contributes one row of the indicated terminal degree.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {K : Type} [CommRing K] (x v y z g : K)

def thirdChild (x v y z : K) (j : Tag) :=
  y * terminalProd x z j.2 + x * y^j.2.card * z^j.1 * terminalProd v z j.2

lemma third_message {b : Limb} (h : Trunk.label b ≠ 0) :
    message x v y z g 2 b 2 = thirdChild x v y z (tag b) := by
  have hn : b ≠ 0 := by rintro rfl; exact h (by simp [Trunk.label])
  obtain ⟨a,c,d⟩ := three_below x v y z g b
  rw [three_limb x v y z g hn]
  simp [transfer,a,c,d,zero_pow h,thirdChild,tag]
  ring

lemma third_input {s : Side} (h : ∀ b ∈ s, Trunk.label b ≠ 0) :
    upperThree x v y z g s 2 =
      starProd x y z (direct s) * ((positive s).map (thirdChild x v y z)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [upperThree,starProd,direct,active,positive,children]
  | cons b s ih =>
    have hb := h b (Multiset.mem_cons_self _ _)
    have hn : b ≠ 0 := by rintro rfl; exact hb (by simp [Trunk.label])
    rw [upper_cons,third_message x v y z g hb,ih (fun c hc => h c (Multiset.mem_cons_of_mem hc))]
    by_cases he : row b=0
    · simp [direct,active,positive,children,he,hn,thirdChild,tag,terminalProd,starProd,mul_assoc]
    simp [direct,active,positive,children,he,hn,hb,mul_left_comm]

def extraTree (u w : Side) :=
  twoJoin x v y (leftState x v y z g u) (rightState x v y z g u)
      (leftState x v y z g w) (rightState x v y z g w) +
    g * upperThree x v y z g u 2 * (y * leftState x v y z g w + x * rightState x v y z g w)

lemma extra_formula {u w : Side} (hw : Trunk.leaves w ≠ 0) :
    scaledCore (n:=2) x v y z g u w = extraTree x v y z g u w := by
  change joined x v y g (upperThree x v y z g u) (upperThree x v y z g w) = _
  simp [joined,Fin.sum_univ_three,vertex,transfer,twoJoin,extraTree,
    (upper_states x v y z g u).1,(upper_states x v y z g u).2,
    (upper_states x v y z g w).1,(upper_states x v y z g w).2,no_third x v y z g hw]
  ring

open Polynomial
variable {s t u w : Side} {j : Tag} (a b r : ℚ)

def reducedThird (j : Tag) :=
  C r * shrunk a j.2 + pulse a * (C r)^j.2.card * (1+X)^j.1 * shrunk b j.2

lemma third_reduce (j : Tag) :
    thirdChild (pulse a) (pulse b) (C r) (1+X) j = X^j.2.card * reducedThird a b r j := by
  rw [thirdChild,shrink,shrink,reducedThird]
  ring

lemma alternative_third (h : Alternative s t u w j) :
    upperThree (pulse a) (pulse b) (C r) (1+X) (shiftG a b r) u 2 =
      X^j.2.card * (starProd (pulse a) (C r) (1+X) (direct u) * reducedThird a b r j) := by
  rw [third_input _ _ _ _ _ (bright_neighbours h.gone h.free),h.single,
    Multiset.map_singleton,Multiset.prod_singleton,third_reduce]
  ring

lemma third_constant (h : Alternative s t u w j) (ha : direct s = 0) :
    eval 0 (reducedThird a b r j) =
      r * (residue a j.2 - r^(direct t).card * residue b j.2) := by
  simp only [reducedThird,eval_add,eval_mul,eval_pow,eval_C,eval_one,eval_X,
    shrunk_zero,pulse,eval_sub,h.size,ha,Multiset.card_zero,zero_add,add_zero,one_pow,pow_succ]
  ring

end D7.State

