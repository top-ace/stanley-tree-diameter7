import D7.ZeroFlipInputs

/-!
# A transverse edge derivative for every surviving core

Use x = -1 + ε y and v = -1 + ε z with g = 0. The first two states
are then closed under all transfers, even at zero centres. At ε = 0
the vertices are independent. After subtraction of the known vertex
term each joined edge contributes the product of the endpoint shares.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk DualNumber

variable {K : Type} [Field K] (y z : K)

def edgeInput (r : K) : DualNumber K := -1 + eps * pin r

def logFlow (m d : K) := pin m * increment d

def response (a : K) := a / (a-1)

def regularEdge : Prop := ∀ i j : ℕ, 0 < i+j → y^i*z^j ≠ 1

def edgeWeight (k : Kind) := y^k.1 * z^k.2

def typeShare (k : Kind) := response (edgeWeight y z k)

def shares (l : Multiset Kind) := (l.map (typeShare y z)).sum

def edgeMass (l : Multiset Kind) := (l.map fun k => 1 - edgeWeight y z k).prod

def startMass (a : Row) := (a.map fun i => 1-z^i).prod

def tipShares (a : Row) := (a.map fun i => response (z^i)).sum

lemma share_add (l k : Multiset Kind) : shares y z (l+k) = shares y z l + shares y z k := by
  simp [shares]

lemma mass_multiply (l k : Multiset Kind) : edgeMass y z (l+k) = edgeMass y z l * edgeMass y z k := by
  simp [edgeMass]

lemma log_flow_mul (a b c d : K) : logFlow a b * logFlow c d = logFlow (a*c) (b+d) := by
  rw [logFlow,logFlow,logFlow,increment_add,map_mul]
  ring

lemma log_flow_pin (a : K) : logFlow a 0 = pin a := by simp [logFlow]

lemma log_flow_one : logFlow (1:K) 0 = 1 := by rw [log_flow_pin,map_one]

lemma log_flow_inj {m n a b : K} (h : m ≠ 0) (e : logFlow m a = logFlow n b) : a=b := by
  have k := congrArg TrivSqZeroExt.fst e
  have r := congrArg TrivSqZeroExt.snd e
  simp [logFlow] at k r
  subst n
  exact mul_left_cancel₀ h r

lemma log_join (m d e r w : K) (hw : w ≠ 1) :
    logFlow m d + edgeInput r * pin w * logFlow m (d+e) =
      logFlow ((1-w)*m) (d + response w*(e-r)) := by
  apply TrivSqZeroExt.ext
  · simp [logFlow,edgeInput]
    ring
  simp [logFlow,edgeInput,response]
  field_simp
  ring

lemma log_tip (r w : K) (h : w ≠ 1) :
    1 + edgeInput r * pin w = logFlow (1-w) (-r * response w) := by
  simpa only [log_flow_one,mul_one,zero_add,zero_sub,mul_neg,neg_mul,mul_comm r _]
    using log_join 1 0 0 r w h

lemma log_terminal (h : regularEdge y z) (r : K) (c : Row) (hc : ∀ i ∈ c, 0 < i) :
    State.terminalProd (edgeInput r) (pin z) c = logFlow (startMass z c) (-r * tipShares z c) := by
  induction c using Multiset.induction_on with
  | empty => simp [State.terminalProd,startMass,tipShares,log_flow_one]
  | cons i c ih =>
    have hi := hc i (Multiset.mem_cons_self ..)
    have hk : z^i ≠ 1 := by simpa using h 0 i (by omega)
    rw [State.terminalProd,Multiset.map_cons,Multiset.prod_cons,←State.terminalProd,
      ←map_pow,log_tip r _ hk,ih (fun j hj => hc j (Multiset.mem_cons_of_mem hj)),log_flow_mul,
      startMass,startMass,Multiset.map_cons,Multiset.prod_cons,tipShares,tipShares,
      Multiset.map_cons,Multiset.sum_cons,mul_add]

def edgeLift (s t : Trunk.Side) : DualNumber K :=
  State.scaledCore (n:=2) (edgeInput y) (edgeInput z) (pin y) (pin z) 0 s t

open Polynomial in
lemma edge_lift_eq {s t u v : Trunk.Side} (m : Trunk.Match s t u v) :
    edgeLift y z s t = edgeLift y z u v := by
  have h := m.core (-1+X*C y) (-1+X*C z) (C y) (C z) 0 (by ring)
  have k := congrArg (eval₂RingHom pin eps) h
  rw [State.map_scaledCore _ _ _ _ _ _ (n:=2) s t,
    State.map_scaledCore _ _ _ _ _ _ (n:=2) u v] at k
  simp only [map_mul,map_add,map_neg,map_one,map_zero,coe_eval₂RingHom,eval₂_C,eval₂_X] at k
  exact k

end D7.Zero
