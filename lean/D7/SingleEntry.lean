import D7.SingleMoment

/-! # The logarithmic coefficients of an ordinary near vertex -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero

abbrev Entry := Kind × Row
def entry (p : Tag) : Entry := (childType p,p.2)
def admissible (p : Entry) : Prop := 0<p.1.1 ∧ ∀ i ∈ p.2, 0 < i

variable {K : Type} [Field K] (y z r : K)

def leg (p : Entry) :=
  rowPoly y z p.2 + line r*C (edgeWeight y z p.1)*rowPoly z z p.2
def massAt (p : Entry) := (1-edgeWeight y z p.1)*startMass z p.2
def firstAt (p : Entry) :=
  -y*tipShares z p.2+typeShare y z p.1*((y-z)*tipShares z p.2-r)
def secondAt (p : Entry) :=
  -(y^2)*tipSquare z p.2+
    typeShare y z p.1*((y^2-z^2)*tipSquare z p.2-r^2) +
    variance (typeShare y z p.1)*((y-z)*tipShares z p.2-r)^2

lemma valid_tips (h : regularEdge y z) (n : ℕ) (hn : 0<n) : z^n≠1 := by
  simpa using h 0 n (by omega)

lemma leg_moment (h : regularEdge y z) {p : Entry} (hp : admissible p) :
    TwoTerms (leg y z r p) (massAt y z p) (firstAt y z r p) (secondAt y z r p) := by
  have k : edgeWeight y z p.1≠1 := h _ _ (Nat.add_pos_left hp.1 _)
  have a := row_moment y z (valid_tips y z h) hp.2
  have b := row_moment z z (valid_tips y z h) hp.2
  have f := combine_moment a b k r
  rw [show -z*tipShares z p.2- -y*tipShares z p.2-r=(y-z)*tipShares z p.2-r by ring,
      show -(z^2)*tipSquare z p.2- -(y^2)*tipSquare z p.2-r^2=(y^2-z^2)*tipSquare z p.2-r^2 by ring] at f
  exact f

lemma massAt_ne (h : regularEdge y z) {p : Entry} (hp : admissible p) :
    massAt y z p≠0 := by
  apply mul_ne_zero (sub_ne_zero.mpr (Ne.symm (h _ _ (Nat.add_pos_left hp.1 _))))
  apply Multiset.prod_ne_zero
  intro he
  obtain ⟨i,hi,eq⟩ := Multiset.mem_map.mp he
  exact valid_tips y z h i (hp.2 i hi) (sub_eq_zero.mp eq).symm

def linkedLeg (p j : Entry) :=
  rowPoly y z p.2 * leg y z y j +
    line r*C (edgeWeight y z p.1)*(rowPoly z z p.2 * leg y z z j)

def firstExtra (b : Kind) (j : Entry) :=
  firstAt y z y j + typeShare y z b*((y-z)*typeShare y z j.1)

def secondExtra (b : Kind) (j : Entry) :=
  secondAt y z y j + typeShare y z b*(secondAt y z z j-secondAt y z y j) +
  variance (typeShare y z b)*(((y-z)*typeShare y z j.1)^2-2*r*((y-z)*typeShare y z j.1))

def linkedCorrection (p j : Entry) :=
  2*variance (typeShare y z p.1)*typeShare y z j.1*tipShares z p.2

lemma link_moment (h : regularEdge y z) {p j : Entry} (hp : admissible p) (hj : admissible j) :
    TwoTerms (linkedLeg y z r p j) (massAt y z p * massAt y z j)
      (firstAt y z r p+firstExtra y z p.1 j)
      (secondAt y z r p+secondExtra y z r p.1 j+(y-z)^2*linkedCorrection y z p j) := by
  have k : edgeWeight y z p.1≠1 := h _ _ (Nat.add_pos_left hp.1 _)
  have a := (row_moment y z (valid_tips y z h) hp.2).mul (leg_moment y z y h hj)
  have b := (row_moment z z (valid_tips y z h) hp.2).mul (leg_moment y z z h hj)
  have e : firstAt y z z j=firstAt y z y j+(y-z)*typeShare y z j.1 := by
    unfold firstAt
    ring
  unfold linkedLeg
  convert combine_moment a b k r using 1
  · rw [massAt,mul_assoc]
  · rw [e,firstExtra,firstAt]
    unfold typeShare
    ring
  rw [e,secondExtra,secondAt,linkedCorrection]
  unfold typeShare
  ring

end D7.Single
