import D7.ZeroPairDirect
import D7.StateTypedJet

/-!
# The transverse response at an isolated zero centre

Use y = z^m and perturb v = x(1+ε), retaining the parameter g required
by the exact palette. Every incident branch has a positive root. Its
ordinary entries have denominator 1 + xz^i and its third entry has
denominator y + xz^i, where i encodes the root type.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

variable (x z : ℚ) (m : ℕ)

def weightRate (w : ℚ) (k : Kind) :=
  x*z^encodeType m k / (w+x*z^encodeType m k)

def responseSum (w : ℚ) (l : TypedTable) :=
  (l.map fun e => weightRate x z m w e.1 * chance x z e.2).sum

def sideResponseSum (w : ℚ) (s : Trunk.Side) :=
  responseSum x z m w (Deck.edges (Deck.bright s))

def massOfTypes (w : ℚ) (s : Trunk.Side) :=
  ((neighbours s).map fun k => w+x*z^encodeType m k).prod

def rootShares (s : Trunk.Side) := ((neighbours s).map (weightRate x z m 1)).sum

def childMass (s : Trunk.Side) :=
  ((Deck.bright s).map fun j => terminalProd x z j.2).prod

def shiftedResponse (w : ℚ) (j : Tag) := weightRate x z m w (childType j) * chanceSum x z j.2

def weightedTerm (w : ℚ) (j : Tag) :=
  (w+x*z^encodeType m (childType j))*terminalProd x z j.2

lemma response_add (w : ℚ) (l k : TypedTable) :
    responseSum x z m w (l+k) = responseSum x z m w l + responseSum x z m w k :=
  by simp [responseSum]

lemma response_by_branch (w : ℚ) (A : Deck.Bag) :
    responseSum x z m w (Deck.edges A) = (A.map (shiftedResponse x z m w)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [responseSum,Deck.edges]
  | cons j A ih =>
    rw [←Multiset.singleton_add,Deck.edges_add,response_add,ih,Multiset.map_add,
      Multiset.sum_add]
    simp [responseSum,Deck.edges,shiftedResponse,chanceSum,Multiset.map_map,
      Multiset.sum_map_mul_left]

lemma mass_by_branch (w : ℚ) (s : Trunk.Side) :
    ((Deck.bright s).map (weightedTerm x z m w)).prod = massOfTypes x z m w s * childMass x z s := by
  rw [massOfTypes,←Deck.bright_types,Multiset.map_map,childMass]
  unfold weightedTerm
  rw [Multiset.prod_map_mul]
  rfl

lemma root_by_branch (s : Trunk.Side) :
    ((Deck.bright s).map (branchChance x z m)).sum = rootShares x z m s := by
  rw [rootShares,←Deck.bright_types,Multiset.map_map]
  rfl

lemma terminal_positive (hx : 0<x) (hz : 0<z) (c : Row) :
    0 < terminalProd x z c := rational_prod_pos _ _ (by intros;positivity)

lemma third_branch_shift (hx : 0 < x) (hz : 0 < z) (j : Tag) :
    thirdChild (fixed x) (flow x 1) (fixed (z^m)) (fixed z) j =
      flow (weightedTerm x z m (z^m) j) (shiftedResponse x z m (z^m) j) := by
  have h : (z^m)^j.2.card*z^j.1=z^encodeType m (childType j) := encode_power z m (childType j)
  have h0 := terminal_positive x z hx hz j.2
  have ne : z^m + x*z^encodeType m (childType j) ≠ 0 := by positivity
  rw [thirdChild,terminal_fixed,terminal_shift hx hz,fixed_pow,fixed_pow,
    mul_assoc (fixed x),fixed_mul,h,fixed,fixed,fixed,flow_mul,flow_mul,flow_mul,zero_add,zero_add]
  rw [flow_mix (by positivity),weightedTerm,shiftedResponse,weightRate]
  have d : z^m * terminalProd x z j.2 + x*z^encodeType m (childType j)*terminalProd x z j.2 =
      (z^m+x*z^encodeType m (childType j))*terminalProd x z j.2 := by ring
  rw [d]
  congr 1
  field_simp
  ring

lemma ordinary_branch_shift (hx : 0 < x) (hz : 0 < z) (j : Tag) (p : ℚ) :
    litTerm (fixed x) (flow x 1) (fixed (z^m)) (fixed z) (flow x p) j =
      flow (weightedTerm x z m 1 j)
        (shiftedResponse x z m 1 j + branchChance x z m j*p) := branch_shift m hx hz j p

end D7.Zero
