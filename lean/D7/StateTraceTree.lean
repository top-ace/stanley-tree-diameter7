import D7.StateTraceBranches

/-!
# The mixed variation at two positive centres

The centre introduces its own share and the contributions on the
incident edges. We keep the correction from its zero rows separately,
since the positive packets do not record those rows.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def headQ (a : ℚ) (s : Side) := signedShare a (mainPacket s)
def headBase (a : ℚ) (s : Side) := normalized a (mainPacket s) * belowBase a s
def headTrace (a : ℚ) (s : Side) :=
  shiftCost a (mainPacket s) + headQ a s * Trunk.leaves s +
    belowCost a s + headQ a s * belowExtra a s

def treeTrace (a : ℚ) (s t : Side) :=
  headTrace a s + headTrace a t + (south a-north a)*headQ a s*headQ a t

variable {a : ℚ} {s t u w : Side}

lemma below_unit (ha : a < 0) (s : Side) : IsUnit (belowBase a s) :=
  (child_trace ha (south a) s).unit.mul (dark_low ha s).unit

lemma side_mass (a : ℚ) (s : Side) :
    Frow a (direct s)*belowBase a s +
      (-1)*2^effective s*Grow a (direct s)*belowBase a s = headBase a s := by
  rw [←add_mul]
  rfl

lemma mass_weight (a : ℚ) (hs : 0 < effective s) :
    headBase a s * headQ a s = (-1)*2^effective s*Grow a (direct s)*belowBase a s := by
  rw [headBase,headQ,mul_right_comm,share_eq (p:=mainPacket s) hs]
  rfl

lemma mass_unit (ha : a < 0) (hs : 0 < effective s) : IsUnit (headBase a s) :=
  (normalized_unit (p:=mainPacket s) ha hs).mul (below_unit ha s)

lemma trace_head (ha : a < 0) (hs : 0 < effective s) (w : Jet) :
    Scored (testSum (south a) (north a) w s) (headBase a s)
      (headTrace a s+(south a-w)*headQ a s) := by
  have e := (trace_low ha s).mix (trace_high ha s w) (d:=headQ a s)
    (by rw [side_mass]; exact mass_unit ha hs) (by rw [side_mass,mass_weight a hs])
  rw [side_mass] at e
  unfold testSum headTrace shiftCost headQ mainPacket
  unfold headQ mainPacket at e
  convert e using 1
  ring

lemma trace_tree (ha : a < 0) (hs : 0 < effective s) (ht : 0 < effective t) :
    Scored (testTotal (south a) (north a) s t) (headBase a s*headBase a t)
      (treeTrace a s t) := by
  have l := (trace_low ha s).mul (trace_head ha ht (south a))
  have r := (trace_high ha s (south a)).mul (trace_head ha ht (north a))
  have e := l.mix r (d:=headQ a s)
    (by rw [←add_mul,side_mass];exact (mass_unit ha hs).mul (mass_unit ha ht))
    (by rw [←add_mul,side_mass,mul_right_comm,mass_weight a hs])
  rw [←add_mul,side_mass] at e
  unfold testTotal treeTrace headTrace shiftCost headQ mainPacket
  unfold headTrace shiftCost headQ mainPacket at e
  convert e using 1
  ring

lemma Window.trace (m : Window s t u w) (ha : a < 0) :
    treeTrace a s t = treeTrace a u w :=
  (trace_tree ha m.es m.et).of_eq (trace_tree ha m.inverse.es m.inverse.et)
    (test_eq _ _ m.compare m.lit)

def tagTrace (a : ℚ) (j : Tag) := signedShare a (strip j)*j.1
def labelTrace (a : ℚ) (s : Side) :=
  headQ a s * Trunk.leaves s + ((positive s).map (tagTrace a)).sum
def rowTrace (a : ℚ) (s : Side) :=
  ((packet s).map (shiftCost a)).sum + backCost a s
def edgeTrace (a : ℚ) (s t : Side) :=
  (south a-north a) * (headQ a s*childShare a s + headQ a t*childShare a t + headQ a s*headQ a t)
def adjustTrace (a : ℚ) (s : Side) := headQ a s * shadeDelta a s

lemma head_split (a : ℚ) (s : Side) :
    headTrace a s = rowTrace a s + labelTrace a s + adjustTrace a s +
      (south a-north a)*headQ a s*childShare a s := by
  unfold headTrace rowTrace belowCost belowExtra childCost traceChild labelTrace adjustTrace
  rw [Multiset.sum_map_add,packet,Multiset.map_cons,Multiset.sum_cons,Multiset.map_map]
  unfold tagTrace
  simp only [mainPacket,Function.comp_def,strip]
  ring

lemma tree_split (a : ℚ) (s t : Side) :
    treeTrace a s t = rowTrace a s+rowTrace a t+
      (labelTrace a s+labelTrace a t+adjustTrace a s+adjustTrace a t+edgeTrace a s t) := by
  rw [treeTrace,head_split,head_split,edgeTrace]
  ring

lemma Window.rows_trace (m : Window s t u w) (a : ℚ) :
    rowTrace a s+rowTrace a t = rowTrace a u+rowTrace a w := by
  have e := congrArg (fun l => (l.map (shiftCost a)).sum)
    (positive_packets m.compare m.lit m.es m.et)
  have h := congrArg (fun l => (l.map (shadeLow a)).sum)
    (regular_zero_rows m.compare m.lit m.es m.et)
  simp only [Multiset.map_add,Multiset.sum_add] at e h
  unfold rowTrace backCost
  rw [add_add_add_comm,e,h,add_add_add_comm]

theorem Window.variation (m : Window s t u w) (ha : a < 0) :
    labelTrace a s+labelTrace a t+adjustTrace a s+adjustTrace a t+edgeTrace a s t =
    labelTrace a u+labelTrace a w+adjustTrace a u+adjustTrace a w+edgeTrace a u w := by
  have h := m.trace ha
  rw [tree_split,tree_split,m.rows_trace,add_right_inj] at h
  exact h

end D7.State
