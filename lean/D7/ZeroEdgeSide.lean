import D7.ZeroEdgeJet

/-!
# First variation of either half at the two-state point

Each limb gives the same constant in both parent states. The slope
difference is the share of its root times y-z. The formulas include
direct terminals and zero children without any exception.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk DualNumber

variable {K : Type} [Field K] (y z : K)

def childShare (b : Limb) := typeShare y z (childType (tag b))

def limbEdge (b : Limb) := childShare y z b * tipShares z (row b)

def subTypes (s : Trunk.Side) := (s.map fun b : Limb => State.below 2 b).sum

def insideEdges (s : Trunk.Side) := ((active s).map (limbEdge y z)).sum

def incidentRoots (s : Trunk.Side) := ((active s).map (childShare y z)).sum

def sideEdges (s : Trunk.Side) :=
  insideEdges y z s + typeShare y z (centreType s) * incidentRoots y z s

def allEdges (s t : Trunk.Side) :=
  sideEdges y z s + sideEdges y z t + typeShare y z (centreType s) * typeShare y z (centreType t)

def halfSlope (s : Trunk.Side) (r : K) :=
  -y * shares y z (subTypes s) + (y-z) * insideEdges y z s + (y-r) * incidentRoots y z s

lemma branch_mass {b : Limb} (hb : b ≠ 0) :
    edgeMass y z (State.below 2 b) = (1-neighbour y z b) * startMass z (row b) := by
  rw [branch_level,ite_eq_right hb,mass_multiply]
  simp [edgeMass,startMass,Multiset.map_map,childType,tag,tipType,edgeWeight,
    neighbour]

lemma branch_shares {b : Limb} (hb : b ≠ 0) :
    shares y z (State.below 2 b) = childShare y z b + tipShares z (row b) := by
  rw [branch_level,ite_eq_right hb,share_add]
  simp [shares,childShare,typeShare,tipShares,edgeWeight,Multiset.map_map,Function.comp_def,tipType]

lemma edge_limb (h : regularEdge y z) (r : K) {b : Limb} (hb : b ≠ 0) :
    State.limbTerm (edgeInput y) (edgeInput z) (pin y) (pin z) (edgeInput r) b =
      logFlow (edgeMass y z (State.below 2 b))
        (-y * shares y z (State.below 2 b) + (y-z) * limbEdge y z b + (y-r) * childShare y z b) := by
  have hp : 0 < (row b).card + label b := by
    rw [add_comm,total_size]
    exact Multiset.card_pos.mpr hb
  have hw : neighbour y z b ≠ 1 := h _ _ hp
  have he : -z * tipShares z (row b) =
      -y * tipShares z (row b) + (y-z)*tipShares z (row b) := by ring
  rw [State.limbTerm,log_terminal y z h _ _ (row_pos b),log_terminal y z h _ _ (row_pos b),
    ←map_pow,←map_pow,mul_assoc (edgeInput r),←map_mul,←neighbour,he,
    log_join _ _ _ _ _ hw,branch_mass y z hb,branch_shares y z hb,limbEdge]
  change _ = logFlow _ (-y * (response (neighbour y z b) + _) +
    (y-z) * (response (neighbour y z b) * _) + (y-r) * response (neighbour y z b))
  congr 1
  ring

lemma sub_types_cons (s : Trunk.Side) (b : Limb) :
    subTypes (b ::ₘ s) = State.below 2 b + subTypes s := by simp [subTypes]

lemma half_slope_cons (s : Trunk.Side) (r : K) {b : Limb} (hb : b ≠ 0) :
    halfSlope y z (b ::ₘ s) r =
      (-y * shares y z (State.below 2 b) + (y-z) * limbEdge y z b + (y-r) * childShare y z b) +
      halfSlope y z s r := by
  simp only [halfSlope,sub_types_cons,share_add,insideEdges,incidentRoots,active,
    Multiset.filter_cons,hb,ne_eq,not_false_eq_true,ite_true,Multiset.singleton_add,Multiset.map_cons,Multiset.sum_cons]
  ring

lemma edge_half (h : regularEdge y z) (r : K) (s : Trunk.Side) :
    State.halfTerm (edgeInput y) (edgeInput z) (pin y) (pin z) (edgeInput r) s =
      logFlow (edgeMass y z (subTypes s)) (halfSlope y z s r) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [State.halfTerm,State.terminalProd,halfSlope,shares,subTypes,edgeMass,insideEdges,
      incidentRoots,active,direct,children,log_flow_one]
  | cons b s ih =>
    by_cases hb : b=0
    · subst b
      rw [State.halfTerm_zero,ih]
      simp [sub_types_cons,branch_level,nil_row,halfSlope,insideEdges,incidentRoots,active]
    rw [State.halfTerm_branch _ _ _ _ _ _ hb,edge_limb y z h _ hb,ih,log_flow_mul,
      sub_types_cons,mass_multiply,half_slope_cons y z _ _ hb]

lemma all_type_mass (s : Trunk.Side) :
    edgeMass y z (State.types (n:=2) s) =
      (1-edgeWeight y z (centreType s))*edgeMass y z (subTypes s) := by
  change edgeMass y z (State.label (n:=2) s ::ₘ subTypes s) = _
  rw [side_level,edgeMass,Multiset.map_cons,Multiset.prod_cons]
  rfl

lemma all_type_shares (s : Trunk.Side) :
    shares y z (State.types (n:=2) s) =
      typeShare y z (centreType s) + shares y z (subTypes s) := by
  change shares y z (State.label (n:=2) s ::ₘ subTypes s) = _
  rw [side_level,shares,Multiset.map_cons,Multiset.sum_cons]
  rfl

end D7.Zero
