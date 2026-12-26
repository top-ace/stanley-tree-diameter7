import D7.Comparison

/-!
# Unrestricted linear functionals on a cut table

No interpolation or choice of colour nodes is needed. For any linear
functional L on R[X], take the size-d weight L((X-L(1))^(d-1)).
The open component gives an honest polynomial and is closed only once.
This also works over rings of truncated series.
-/

noncomputable section
open Polynomial
namespace D7.Hub
open Graph Cuts Edges

variable {R : Type} [CommRing R] (L : R[X] →ₗ[R] R)

def step : R[X] := X - C (L 1)
def block (n : ℕ) := L (step L ^ (n-1))
def parts (s : Part) := (s.map (block L)).prod
def marked (r : Record) := C (parts L r.closed) * step L ^ r.extra
def entries (s : Table) := (s.map (marked L)).sum
def branch (W : R[X]) := C (L W) + step L * W
def total (d : Data) := (d.map (parts L)).sum

lemma scalar (a : R) (p : R[X]) : L (C a * p)=a * L p := by
  rw [C_mul',map_smul,smul_eq_mul]

lemma forget (r : Record) : L (marked L r) = parts L (close r) := by
  rw [marked,scalar,close,parts,parts,Multiset.map_cons,Multiset.prod_cons,block,Nat.add_sub_cancel,mul_comm]

lemma total_entries (s : Table) : total L (data s) = L (entries L s) := by
  simp only [entries,map_list_sum,List.map_map,Function.comp_def,forget,
    total,data,Multiset.map_coe,Multiset.sum_coe]

lemma append_parts (p q : Part) : parts L (p+q)=parts L p * parts L q := by
  simp [parts]

lemma grow (a b : Record) : marked L (join a b) + marked L (dropEdge a b) =
    marked L a * branch L (marked L b) := by
  rw [branch,forget]
  simp only [marked,join,dropEdge,pow_add,append_parts,map_mul,pow_one]
  ring

lemma branch_list {α : Type} (l : List α) (f : α → R[X]) :
    (l.map fun i => branch L (f i)).sum = branch L ((l.map f).sum) := by
  simp [branch,map_list_sum,List.sum_map_add,List.sum_map_mul_left,Function.comp_def]

lemma entries_graft (s t : Table) :
    entries L (graft s t) = entries L s * branch L (entries L t) := by
  simp only [entries,graft,sum_flat,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,grow,List.sum_map_mul_left,List.sum_map_mul_right,branch_list]

lemma entries_leaf : entries L leaf = 1 := by
  simp [entries,leaf,marked,parts]

lemma entries_sprout {α : Type} (f : α → Table) (l : List α) :
    entries L (sprout f l) = (l.map fun x => branch L (entries L (f x))).prod := by
  induction l with
  | nil => exact entries_leaf L
  | cons x l ih =>
    rw [sprout,entries_graft,ih,List.map_cons,List.prod_cons,mul_comm]

lemma entries_centre {n : ℕ} (s : Multiset (Shape n)) :
    entries L (centre s) = (s.map fun a => branch L (entries L (rooted n a))).prod := by
  rw [centre,entries_sprout,←Multiset.prod_coe,←Multiset.map_coe,Multiset.coe_toList]

def joined (P Q : R[X]) := L P * L Q + L (step L * P * Q)

theorem join_formula {n : ℕ} (s t : Multiset (Shape n)) :
    total L (cutTable s t) = joined L (entries L (centre s)) (entries L (centre t)) := by
  rw [cutTable,total_entries,entries_graft,joined,branch,mul_add,map_add,
    mul_comm _ (C _),scalar,mul_comm (L _)]
  congr 1
  ring_nf

lemma leaf_factor : branch L 1 = X := by simp [branch,step]

/-- A terminal with k original leaves. This also covers k=0. -/
lemma star_entry (b : Trunk.Star) : entries L (rooted 1 b) = X ^ b.card := by
  change entries L (centre (n:=0) b) = _
  refine (entries_centre L (n:=0) b).trans ?_
  change (b.map (fun _ : Unit => branch L (entries L leaf))).prod = _
  rw [entries_leaf,leaf_factor,Multiset.map_const',Multiset.prod_replicate]

def limb (a : Trunk.Tag) : R[X] :=
  X ^ a.1 * (a.2.map fun k => branch L (X^k)).prod

theorem limb_entry (b : Trunk.Limb) : entries L (rooted 2 b) = limb L (Trunk.tag b) := by
  change entries L (centre (n:=1) b) = _
  refine (entries_centre L (n:=1) b).trans ?_
  change (b.map (fun s : Trunk.Star => branch L (entries L (rooted 1 s)))).prod = _
  simp only [star_entry]
  conv_lhs => rw [←Trunk.split_null b]
  rw [Multiset.map_add,Multiset.prod_add,Multiset.map_replicate,Multiset.prod_replicate,
    Multiset.card_zero,pow_zero,leaf_factor]
  simp only [limb,Trunk.tag,Trunk.row,Trunk.label,Multiset.map_map,Function.comp_def]

def side (s : Trunk.Side) := ((s.map Trunk.tag).map (fun a => branch L (limb L a))).prod

theorem side_entry (s : Trunk.Side) : entries L (centre (n:=2) s)=side L s := by
  refine (entries_centre L (n:=2) s).trans ?_
  change (s.map (fun b : Trunk.Limb => branch L (entries L (rooted 2 b)))).prod = _
  simp [limb_entry,side]

theorem edge {s t u v : Trunk.Side} (m : Trunk.Match s t u v) :
    joined L (side L s) (side L t)=joined L (side L u) (side L v) := by
  rw [←side_entry,←side_entry,←side_entry,←side_entry]
  exact (join_formula L (n:=2) s t).symm.trans ((congrArg (total L) m.cuts).trans
    (join_formula L (n:=2) u v))

end D7.Hub
