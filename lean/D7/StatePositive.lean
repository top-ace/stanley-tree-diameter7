import D7.StateChild
import D7.StateFormula

/-!
# Two positive centres

The exact formula below is valid over any commutative ring. Its
second product is the selected-centre weight with x withheld, so
joining the two half-trees uses no inverse at x = 0.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {K : Type} [CommRing K] (x v y z g : K)

lemma term_leaf (k w : K) (s : Side) :
    ordinaryTerm x v y z g k w (0 ::ₘ s) = ordinaryTerm x v y z g k w s := by
  simp [ordinaryTerm,direct,active,positive,zeroRows,children,nil_row]

lemma term_dark (k w : K) {b : Limb} (hb : b ≠ 0) (hl : Trunk.label b = 0) (s : Side) :
    ordinaryTerm x v y z g k w (b ::ₘ s) =
      darkTerm x v y z g k w (row b) * ordinaryTerm x v y z g k w s := by
  have hr : row b ≠ 0 := by
    intro e
    apply hb
    rw [simple_eq e,hl,Multiset.replicate_zero]
  simp [ordinaryTerm,direct,active,positive,zeroRows,children,hb,hl,hr]
  ring

lemma term_lit (k w : K) {b : Limb} (hl : Trunk.label b ≠ 0) (s : Side) :
    ordinaryTerm x v y z g k w (b ::ₘ s) =
      litTerm x v y z w (tag b) * ordinaryTerm x v y z g k w s := by
  have hb : b ≠ 0 := by rintro rfl; exact hl (by simp [Trunk.label])
  by_cases hr : row b=0
  · simp [ordinaryTerm,direct,active,positive,zeroRows,children,hb,hr,litTerm,tag,terminalProd]
    ring
  simp [ordinaryTerm,direct,active,positive,zeroRows,children,hb,hl,hr]
  ring

lemma effective_cons (b : Limb) (s : Side) :
    effective (b ::ₘ s) = if Trunk.label b = 0 then effective s else effective s+1 := by
  by_cases hb : b=0
  · subst b
    simp [effective,direct,active,positive,children,nil_row,Trunk.label]
  by_cases hr : row b=0
  · have hl : Trunk.label b ≠ 0 := by
      intro e
      apply hb
      rw [simple_eq hr,e,Multiset.replicate_zero]
    simp [effective,direct,active,positive,children,hb,hr,hl]
    omega
  by_cases hl : Trunk.label b=0 <;> simp [effective,direct,active,positive,children,hb,hr,hl,add_assoc]

lemma upper_cons (b : Limb) (s : Side) (i : Fin 3) :
    upperThree x v y z g (b ::ₘ s) i = message x v y z g 2 b i * upperThree x v y z g s i := by
  simp [upperThree]

def leftState (s : Side) := ordinaryTerm x v y z g 1 x s
def rightState (s : Side) := y^effective s * z^Trunk.leaves s * ordinaryTerm x v y z g y v s

lemma upper_states (s : Side) :
    upperThree x v y z g s 0 = leftState x v y z g s ∧
    upperThree x v y z g s 1 = rightState x v y z g s := by
  unfold leftState rightState
  induction s using Multiset.induction_on with
  | empty =>
    simp [upperThree,ordinaryTerm,terminalProd,direct,active,children,positive,
      zeroRows,Trunk.leaves,effective]
  | cons b s ih =>
    rw [upper_cons,upper_cons,ih.1,ih.2,effective_cons]
    by_cases hb : b=0
    · subst b
      have h0 : message x v y z g 2 (0 : Limb) = tip z := rfl
      simp [h0,tip,term_leaf,Trunk.label,Trunk.leaves,pow_succ]
      ring
    have he : Trunk.leaves (b ::ₘ s) = Trunk.leaves s := by simp [Trunk.leaves,Ne.symm hb]
    rw [he]
    by_cases hl : Trunk.label b = 0
    · rw [(dark_limb x v y z g hb hl).1,(dark_limb x v y z g hb hl).2,
        term_dark x v y z g 1 x hb hl,term_dark x v y z g y v hb hl,ite_eq_left hl]
      exact ⟨rfl,by ring⟩
    rw [(lit_limb x v y z g hl).1,(lit_limb x v y z g hl).2,
      term_lit x v y z g 1 x hl,term_lit x v y z g y v hl,ite_eq_right hl,pow_succ]
    exact ⟨rfl,by ring⟩

lemma no_third {s : Side} (h : Trunk.leaves s ≠ 0) : upperThree x v y z g s 2 = 0 := by
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem
    (Multiset.count_pos.mp (Nat.pos_of_ne_zero h))
  have h0 : message x v y z g 2 (0 : Limb) = tip z := rfl
  rw [upper_cons,h0]
  simp [tip]

theorem positive_centres {s t : Side} (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0) :
    scaledCore (n:=2) x v y z g s t = twoJoin x v y
      (leftState x v y z g s) (rightState x v y z g s)
      (leftState x v y z g t) (rightState x v y z g t) := by
  change joined x v y g (upperThree x v y z g s) (upperThree x v y z g t) = _
  simp [joined,Fin.sum_univ_three,vertex,transfer,twoJoin,
    (upper_states x v y z g s).1,(upper_states x v y z g s).2,
    (upper_states x v y z g t).1,(upper_states x v y z g t).2,
    no_third x v y z g hs,no_third x v y z g ht]
  ring

end D7.State

