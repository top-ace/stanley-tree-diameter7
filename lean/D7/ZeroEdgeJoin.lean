import D7.ZeroEdgeSide

/-!
# The typed edge score is determined by the cut table

The edge score is a field identity, so the variables may later be
rational functions. This avoids limiting arguments at exceptional
colours or poles. There is no assumption on the signs of the centres.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk DualNumber

variable {K : Type} [Field K] (y z : K)

def ordinaryHalf (s : Trunk.Side) (r : K) :=
  State.halfTerm (edgeInput y) (edgeInput z) (pin y) (pin z) (edgeInput r) s

def sideResponse (s : Trunk.Side) := typeShare y z (centreType s)

def entrySlope (s : Trunk.Side) :=
  -y * shares y z (State.types (n:=2) s) + (y-z) * sideEdges y z s

def rootConstant (s : Trunk.Side) := edgeMass y z (State.types (n:=2) s)

def linkEntry (s : Trunk.Side) (r : K) :=
  ordinaryHalf y z s y +
    edgeInput r * (pin (edgeWeight y z (centreType s)) * ordinaryHalf y z s z)

lemma edge_regular_centre (h : regularEdge y z) {s : Trunk.Side} (hs : Alive s) :
    edgeWeight y z (centreType s) ≠ 1 :=
  h _ _ (Nat.add_pos_left (centre_positive hs) _)

lemma edge_slope_diff (s : Trunk.Side) :
    halfSlope y z s z = halfSlope y z s y + (y-z)*incidentRoots y z s := by
  simp [halfSlope]

lemma link_entry (h : regularEdge y z) {s : Trunk.Side} (hs : Alive s) (r : K) :
    linkEntry y z s r = logFlow (rootConstant y z s)
      (entrySlope y z s + (y-r)*sideResponse y z s) := by
  rw [linkEntry,ordinaryHalf,ordinaryHalf,edge_half y z h,edge_half y z h,edge_slope_diff,
    ←mul_assoc,log_join _ _ _ _ _ (edge_regular_centre y z h hs),
    rootConstant,all_type_mass,entrySlope,all_type_shares,sideEdges,sideResponse,
    halfSlope,typeShare]
  congr 1
  ring

lemma joint_entry (h : regularEdge y z) {s t : Trunk.Side} (hs : Alive s) (ht : Alive t) :
    edgeLift y z s t = logFlow (y * (rootConstant y z s * rootConstant y z t))
      (entrySlope y z s + entrySlope y z t + (y-z)*sideResponse y z s*sideResponse y z t) := by
  have k (r : Trunk.Side) : pin y ^ (active r).card * pin z ^ Trunk.leaves r =
      pin (edgeWeight y z (centreType r)) := by
    rw [←map_pow,←map_pow,←map_mul];rfl
  rw [edgeLift,State.binary_core,State.twoJoin,k,k]
  change pin y * (ordinaryHalf y z s y * linkEntry y z t y +
    edgeInput y * (pin (edgeWeight y z (centreType s)) * ordinaryHalf y z s z) *
      linkEntry y z t z) = _
  rw [link_entry y z h ht,link_entry y z h ht,sub_self,zero_mul,add_zero,
    ordinaryHalf,ordinaryHalf,edge_half y z h,edge_half y z h,edge_slope_diff]
  rw [log_flow_mul,←mul_assoc (edgeInput y),mul_assoc (edgeInput y * _),log_flow_mul]
  rw [show halfSlope y z s y + (y-z)*incidentRoots y z s +
      (entrySlope y z t + (y-z)*sideResponse y z t) =
      (halfSlope y z s y + entrySlope y z t) +
      ((y-z)*incidentRoots y z s+(y-z)*sideResponse y z t) by ring]
  rw [log_join _ _ _ _ _ (edge_regular_centre y z h hs),←log_flow_pin y,log_flow_mul,zero_add]
  have he : rootConstant y z s =
      (1-edgeWeight y z (centreType s))*edgeMass y z (subTypes s) := all_type_mass y z s
  rw [he,mul_assoc (1-edgeWeight y z _)]
  congr 1
  simp only [entrySlope,all_type_shares,halfSlope,sideEdges,sideResponse,typeShare]
  ring

lemma core_log (h : regularEdge y z) {s t : Trunk.Side} (hs : Alive s) (ht : Alive t) :
    edgeLift y z s t = logFlow (y * (rootConstant y z s * rootConstant y z t))
      (-y * shares y z (State.types (n:=2) s + State.types (n:=2) t) + (y-z) * allEdges y z s t) := by
  rw [joint_entry y z h hs ht,share_add,entrySlope,entrySlope,allEdges,sideResponse,sideResponse]
  congr 1
  ring

lemma root_nonzero (h : regularEdge y z) {s : Trunk.Side} (hs : Alive s) : rootConstant y z s ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro he
  obtain ⟨k,hk,e⟩ := Multiset.mem_map.mp he
  exact h _ _ (State.types_pos (n:=2) (deep_nonzero hs).1 hk) (sub_eq_zero.mp e).symm

theorem all_edges_eq {s t u v : Trunk.Side} (m : Trunk.Match s t u v)
    (h : regularEdge y z) (hy : y ≠ 0) (hd : y ≠ z) :
    allEdges y z s t = allEdges y z u v := by
  have e := edge_lift_eq y z m
  rw [core_log y z h m.left m.right,core_log y z h m.left' m.right',m.types] at e
  have k := log_flow_inj (mul_ne_zero hy (mul_ne_zero (root_nonzero y z h m.left)
    (root_nonzero y z h m.right))) e
  exact mul_left_cancel₀ (sub_ne_zero.mpr hd) (add_left_cancel k)

end D7.Zero
