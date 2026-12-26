import D7.RowRecTrans

/-!
# The three side increments

After removing the ordinary terminal product, a side is a product
indexed by known zero rows and known positive neighbour types times
one increment indexed by its typed terminal edges.
-/

noncomputable section
open DualNumber
namespace D7.RowRec
open D7.Zero (pin increment increment_add neighbours brightLabels TypedTable)
open Trunk (Kind Limb tag childType row label zeroRows leaves children)

variable {K : Type} [Field K] (x y z a : K)

def transit (s : Trunk.Side) :=
  State.upperThree (pin x) (varyingV x z) (pin y) (pin z) (varyingG x y a) s

def zeroTransit (i : Fin 3) (c : Row) : DualNumber K :=
  State.transfer (pin x) (varyingV x z) (pin y) (varyingG x y a)
    ![State.terminalProd (pin x) (pin z) c,
      pin y^c.card*State.terminalProd (varyingV x z) (pin z) c,
      State.starProd (pin x) (pin y) (pin z) c] i

def edgeSlope (i : Fin 3) (A : TypedTable) :=
  (A.map fun p => rootSlope x y z i p.1 * tipSlope x z p.2).sum

def slant (i : Fin 3) (s : Trunk.Side) :=
  edgeSlope x y z i (Deck.edges (Deck.bright s))

def axis (i : Fin 3) (s : Trunk.Side) :=
  ((neighbours s).map (parentTerm x y z i)).prod *
    ((zeroRows s).map (zeroTransit x y z a i)).prod

def terminalAxis (c : Row) := State.terminalProd (pin x) (pin z) c

lemma dark_increment {b : Limb} (hb : b≠0) (hl : label b=0) (i : Fin 3) :
    State.message (pin x) (varyingV x z) (pin y) (pin z) (varyingG x y a) 2 b i =
      zeroTransit x y z a i (row b) := by
  obtain ⟨h₀,h₁,h₂⟩ := State.three_below (pin x) (varyingV x z) (pin y)
    (pin z) (varyingG x y a) b
  rw [State.three_limb _ _ _ _ _ hb,zeroTransit]
  rcases State.states i with rfl|rfl|rfl <;> simp [State.transfer,h₀,h₁,h₂,hl]

lemma terminalAxis_add (c d : Row) :
    terminalAxis x z (c+d)=terminalAxis x z c*terminalAxis x z d := by
  simp [terminalAxis,State.terminalProd]

lemma edgeSlope_add (i : Fin 3) (A B : TypedTable) :
    edgeSlope x y z i (A+B)=edgeSlope x y z i A+edgeSlope x y z i B := by simp [edgeSlope]

lemma slant_cons (i : Fin 3) {b : Limb} (hl : label b≠0) (s : Trunk.Side) :
    slant x y z i (b ::ₘ s)=rootSlope x y z i (childType (tag b)) *
      form (tipSlope x z) (row b) + slant x y z i s := by
  have he : Deck.bright (b ::ₘ s)=tag b ::ₘ Deck.bright s := by simp [Deck.bright,hl]
  rw [slant,he,Deck.edges,Multiset.cons_bind,edgeSlope_add]
  congr 1
  rw [edgeSlope,Multiset.map_map,form,←Multiset.sum_map_mul_left]
  rfl

lemma transit_formula (reg : TransRegular x y z) {s : Trunk.Side} (hs : leaves s=0) (i : Fin 3) :
    transit x y z a s i=terminalAxis x z (brightLabels s) *
      axis x y z a i s * increment (slant x y z i s) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [transit,State.upperThree,terminalAxis,State.terminalProd,axis,neighbours,zeroRows,
      children,brightLabels,slant,edgeSlope,Deck.edges,Deck.bright]
  | cons b s ih =>
    have hb : b≠0 := by rintro rfl; simp [leaves] at hs
    have ht : leaves s=0 := by simpa [leaves,hb,Ne.symm hb] using hs
    rw [transit,State.upper_cons,←transit,ih ht]
    by_cases hl : label b=0
    · have hr : row b≠0 := by
        intro he
        exact hb (by rw [Trunk.simple_eq he,hl,Multiset.replicate_zero])
      rw [dark_increment x y z a hb hl]
      simp [brightLabels,axis,neighbours,zeroRows,children,hr,hl,slant,Deck.bright]
      ring
    have e : zeroRows (b ::ₘ s) = zeroRows s := by
      by_cases hr : row b=0 <;> simp [zeroRows,children,hr,hl]
    rw [bright_increment x y z a reg hl,slant_cons x y z i hl,increment_add]
    simp only [axis,e,brightLabels,neighbours,Multiset.filter_cons,hl,ne_eq,not_false_eq_true,
      ite_true,Multiset.singleton_add,Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons,
      terminalAxis_add,Function.comp_apply]
    unfold terminalAxis
    ring

lemma slant_one (s : Trunk.Side) : slant x y z 1 s=slant x y z 0 s := by
  simp [slant,edgeSlope,rootSlope,parentBase]

lemma slant_total {s t u v : Trunk.Side} (h : D7.Zero.BrightGood s t u v) (i : Fin 3) :
    slant x y z i s+slant x y z i t=slant x y z i u+slant x y z i v := by
  have he := h.2
  rw [Deck.edges_add,Deck.edges_add] at he
  rw [slant,slant,slant,slant,←edgeSlope_add,←edgeSlope_add,he]

end D7.RowRec
