import D7.RowRecStarOneRay

/-!
# Reading the direct labels at a single zero edge

Dividing by the known product over both endpoints leaves exactly
the reciprocal univariate product on the direct labels. Its factors
recover their exponents with multiplicities.
-/

noncomputable section
namespace D7.RowRec
open Trunk (direct zeroRows)
open State (terminalProd starProd effective univariate)
open D7.Zero (formalZ varY_ne)

variable {s t u v : Trunk.Side}

lemma reflected_zero {P Q : Poly} (h : reflectAt ℚ P=reflectAt ℚ Q) : P=Q := by
  have k : AtValue 0 (reflectAt ℚ (P-Q)) 0 := by rw [map_sub,h,sub_self];exact at_zero _
  have r := bounded_reflection k
  rw [map_zero] at r
  exact sub_eq_zero.mp r

lemma direct_reflection (c : Row) : terminalProd (-1) formalZ c =
    reflectAt ℚ (univariate c) * starProd (-1) 0 formalZ c := by
  have nz : formalZ≠0 := varY_ne _
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd,univariate,starProd]
  | cons i c ih =>
    have q : 1 + -1*formalZ^i = (1-(formalZ⁻¹)^i)*(0 + -1*formalZ^i) := by
      rw [inv_pow,sub_mul,zero_add,one_mul,neg_one_mul,mul_neg,
        inv_mul_cancel₀ (pow_ne_zero _ nz)]
      ring
    rw [terminalProd,Multiset.map_cons,Multiset.prod_cons,←terminalProd,
      State.univariate_cons,map_mul,map_sub,map_one,map_pow,reflectAt_X,
      starProd,Multiset.map_cons,Multiset.prod_cons,←starProd,ih,q,←D7.Zero.formalZ]
    ring

lemma star_origin_ne (c : Row) : starProd (-1) 0 formalZ c≠0 := by
  rw [starProd,Ne,Multiset.prod_eq_zero_iff]
  intro h
  obtain ⟨i,_,eq⟩ := Multiset.mem_map.mp h
  rw [zero_add,neg_one_mul] at eq
  exact (neg_ne_zero.mpr (pow_ne_zero i (show formalZ≠0 from varY_ne _))) eq

theorem OneSpoke.tips (e : OneSpoke s t u v) : direct s=direct u := by
  by_cases hs : effective s=0
  · have h := (State.bare_parts hs).1
    have k := e.direct_count
    rw [h,Multiset.card_zero] at k
    exact h.trans (Multiset.card_eq_zero.mp k.symm).symm
  have w := e.origin hs
  rw [direct_reflection,direct_reflection,mul_assoc,mul_assoc,←star_add,←star_add,
    oneRow,oneRow,←bareLabels,←bareLabels,e.bare_labels] at w
  exact State.univariate_injective (fun _ hi => State.direct_pos s hi)
    (fun _ hi => State.direct_pos u hi)
    (reflected_zero (mul_right_cancel₀ (star_origin_ne _) w))

theorem OneSpoke.prepared (e : OneSpoke s t u v) : Single.Prepared s t u v :=
  e.completed e.tips

end D7.RowRec
