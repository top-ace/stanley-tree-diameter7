import D7.EdgeSplit

/-!
# Open root components and the unrooted cut data

A cut record contains one open component and a multiset of closed ones.
The size of the open component is stored minus one. Keeping the new edge
has weight 1-y and dropping it has weight y. All calculations take place
in the same bivariate polynomial ring as the branch encoding.
-/

noncomputable section
open Polynomial
namespace D7.Cuts
open D7.Edges

abbrev Part := Multiset ℕ

structure Record where
  extra : ℕ
  closed : Part

def close (a : Record) : Part := (a.extra + 1) ::ₘ a.closed

def join (a b : Record) : Record :=
  ⟨a.extra + b.extra + 1, a.closed + b.closed⟩

def dropEdge (a b : Record) : Record :=
  ⟨a.extra, a.closed + close b⟩

abbrev Table := List Record

def graft (s t : Table) : Table :=
  s.flatMap fun a => t.flatMap fun b => [join a b, dropEdge a b]

def leaf : Table := [⟨0, 0⟩]

def y' : P := C y
def q : P := 1 - y'

def keepMass (parts : Part) : P := (parts.map (fun k => q^(k-1))).prod
def marks (parts : Part) : P := (parts.map (fun k => (X : P)^k)).sum
def weight (a : Record) : P :=
  q^a.extra * keepMass a.closed * y'^a.closed.card

def rootTerm (a : Record) : P := weight a * X^(a.extra+1)
def otherTerm (a : Record) : P := weight a * marks a.closed

def score (parts : Part) : P :=
  keepMass parts * y'^(parts.card-1) * marks parts

lemma score_close (a : Record) :
    score (close a) = rootTerm a + otherTerm a := by
  simp only [score, close, keepMass, marks, Multiset.map_cons, Multiset.prod_cons,
    Multiset.sum_cons, Multiset.card_cons, Nat.add_sub_cancel, rootTerm, otherTerm,
    weight, mul_add]

lemma weight_join (a b : Record) :
    weight (join a b) = q * weight a * weight b := by
  simp only [weight, join, keepMass, Multiset.map_add, Multiset.prod_add,
    Multiset.card_add, pow_add, pow_one]
  ring

lemma weight_drop (a b : Record) :
    weight (dropEdge a b) = y' * weight a * weight b := by
  simp only [weight, dropEdge, close, keepMass, Multiset.map_add, Multiset.map_cons,
    Multiset.prod_add, Multiset.prod_cons, Multiset.card_add, Multiset.card_cons,
    Nat.add_sub_cancel, pow_add, pow_one]
  ring

lemma weight_step (a b : Record) :
    weight (join a b) + weight (dropEdge a b) = weight a * weight b := by
  rw [weight_join, weight_drop, q]
  ring

lemma root_step (a b : Record) :
    rootTerm (join a b) + rootTerm (dropEdge a b) =
      rootTerm a * (q * rootTerm b + y' * weight b) := by
  rw [rootTerm, rootTerm, weight_join, weight_drop]
  simp only [join, dropEdge, rootTerm, pow_add, pow_one]
  ring

lemma other_step (a b : Record) :
    otherTerm (join a b) + otherTerm (dropEdge a b) =
      otherTerm a * weight b + weight a * (otherTerm b + y' * rootTerm b) := by
  rw [otherTerm, otherTerm, weight_join, weight_drop]
  simp only [join, dropEdge, close, otherTerm, marks, Multiset.map_add, Multiset.sum_add,
    Multiset.map_cons, Multiset.sum_cons, rootTerm, q]
  ring

def total (f : Record → P) (s : Table) : P := (s.map f).sum

lemma flat_total {α : Type} (l : List α) (f : Record → P) (g : α → Table) :
    total f (l.flatMap g) = (l.map fun a => total f (g a)).sum := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    unfold total at *
    rw [List.map_append, List.sum_append, ih]

lemma total_graft (f : Record → P) (s t : Table) :
    total f (graft s t) =
      (s.map (fun a => (t.map fun b => f (join a b) + f (dropEdge a b)).sum)).sum := by
  simp only [graft, flat_total]
  simp [total]

def mass := total weight
def opened := total rootTerm
def outside := total otherTerm

lemma mass_graft (s t : Table) : mass (graft s t) = mass s * mass t := by
  unfold mass
  rw [total_graft]
  simp only [weight_step, List.sum_map_mul_left,
    List.sum_map_mul_right, total]

lemma opened_graft (s t : Table) :
    opened (graft s t) = opened s * (q * opened t + y' * mass t) := by
  simp only [opened, mass]
  rw [total_graft]
  simp only [root_step, List.sum_map_mul_left, List.sum_map_add,
    List.sum_map_mul_right, total]

lemma outside_graft (s t : Table) :
    outside (graft s t) =
      outside s * mass t + mass s * (outside t + y' * opened t) := by
  simp only [outside, mass, opened]
  rw [total_graft]
  simp only [other_step, List.sum_map_add,
    List.sum_map_mul_left, List.sum_map_mul_right, total]

/-- The coefficient table of the ordinary component-size polynomial.
Repeated partitions keep their multiplicities. -/
def data (s : Table) : Multiset Part := ↑(s.map close)

lemma read_data (s : Table) :
    ((data s).map score).sum = opened s + outside s := by
  simp only [data, Multiset.map_coe, List.map_map, Function.comp_def, score_close,
    opened, outside, total, Multiset.sum_coe, List.sum_map_add]

end D7.Cuts
