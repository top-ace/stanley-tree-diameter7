import D7.ZeroPrivateRows

/-!
# The first variation at all the independent zero vertices

The ordinary positive type terms, the terminal labels and the zero
biases are removed using the actual comparison data. The remaining
score records the positive neighbours of the isolated centre and
the contributions of the other zero rows.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

def litKinds (s : Trunk.Side) := (positive s).map childType
def allLit (s t : Trunk.Side) := centreType t ::ₘ (litKinds s + litKinds t)
def allZero (s t : Trunk.Side) := degree s ::ₘ widths t

variable {s t u v : Trunk.Side}

lemma private_interior (hs : leaves s=0) (ht : leaves t≠0) :
    ((inner s t).filter fun p => p.2 ≠ 0) = allLit s t := by
  rw [inner,Multiset.filter_add,allChildren,Multiset.map_add,Multiset.filter_add,
    Trunk.positive_types,Trunk.positive_types]
  simp [centres,centreType,hs,ht,allLit,litKinds,Multiset.singleton_add,Multiset.filter_singleton]

lemma Quiet.all_lit (m : Quiet s t u v) : allLit s t=allLit u v := by
  rw [←private_interior m.bare m.lit,←private_interior m.bare' m.lit',m.trees.interior]

variable (y z g : ℚ)

def rateRatio (p : ℕ) := ratio y g p / y

def plainTerms (s : Trunk.Side) :=
  labelSum z (terminals s) + typeValue y z (litKinds s)

def darkCorrection (r : ℕ → ℚ) (c : Row) := (r c.card-1)*labelSum z c

def jointCorrection (r : ℕ → ℚ) (l : Multiset Row) :=
  (l.map (darkCorrection z r)).sum

def weightTerm (t : Trunk.Side) := y^degree t * z^leaves t

def dataScore (r : ℕ → ℚ) (s t : Trunk.Side) :=
  (r (degree s)-1)*centreSum y z s + jointCorrection z r (zeroRows t) +
    (((allZero s t).map r).prod-1) * weightTerm y z t

lemma lit_scores (l : Deck.Bag) :
    (l.map (litScore y z)).sum =
      labelSum z (l.map Prod.snd).sum + typeValue y z (l.map childType) := by
  induction l using Multiset.induction_on with
  | empty => simp [litScore,labelSum,typeValue]
  | cons a l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.map_cons,Multiset.sum_cons,
      label_sum_add,Multiset.map_cons,typeValue,typeValue,Multiset.map_cons,Multiset.sum_cons]
    unfold litScore State.labelsAt labelSum childType
    ring

lemma dark_scores (l : Multiset Row) :
    (l.map (darkScore y z g)).sum =
      labelSum z l.sum + biases y g (l.map Multiset.card) +
        jointCorrection z (rateRatio y g) l := by
  induction l using Multiset.induction_on with
  | empty => simp [labelSum,biases,jointCorrection]
  | cons c l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.sum_cons,label_sum_add,
      Multiset.map_cons,biases,biases,jointCorrection,jointCorrection,
      Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons]
    unfold darkScore darkCorrection rateRatio State.labelsAt labelSum
    ring

lemma regular_cost (s : Trunk.Side) :
    costs y z g s = plainTerms y z s + biases y g (widths s) +
      jointCorrection z (rateRatio y g) (zeroRows s) := by
  rw [costs,lit_scores,dark_scores,plainTerms,terminals,tip_split,label_sum_add,
    label_sum_add,litKinds,widths]
  unfold State.labelsAt labelSum
  ring

lemma centre_explicit (s : Trunk.Side) :
    centreSum y z s = labelSum z (direct s) + typeValue y z (litKinds s) := by
  rw [centre_value,neighbours_parts]
  simp [typeValue,litKinds,labelSum,Multiset.map_map,Function.comp_def,tipType]

lemma star_terms (l : Deck.Bag) :
    (l.map (starLit y z)).sum =
      labelSum z (l.map Prod.snd).sum + typeValue y z (l.map childType)/y := by
  induction l using Multiset.induction_on with
  | empty => simp [labelSum,typeValue]
  | cons a l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.map_cons,Multiset.sum_cons,
      label_sum_add,Multiset.map_cons,typeValue,typeValue,Multiset.map_cons,Multiset.sum_cons]
    unfold starLit State.labelsAt labelSum childType
    ring

lemma star_cost (h : zeroRows s=0) :
    State.thirdCost y z s =
      plainTerms y z s + (1/y-1) * centreSum y z s := by
  rw [State.thirdCost,star_terms,centre_explicit,plainTerms,terminals,tip_split,h,
    Multiset.sum_zero,zero_add,label_sum_add,litKinds]
  unfold State.labelsAt labelSum
  ring

end D7.Zero
