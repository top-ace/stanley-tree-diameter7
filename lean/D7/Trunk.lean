import D7.Diameter
import D7.StateLabels

/-!
# The two prunings in branch coordinates

A child of a centre in the twice-pruned tree is encoded by its
number of original leaves and the positive leaf labels of its other
children.  Direct neighbours removed at either pruning are kept apart.
-/
noncomputable section
open scoped Classical
open SimpleGraph
namespace D7.Trunk
open Edges Graph Geometry Cuts

abbrev Row := Multiset ℕ
abbrev Tag := ℕ × Row
abbrev Star := Multiset Unit
abbrev Limb := Multiset Star
abbrev Side := Multiset Limb

def label (b : Limb) := b.count 0
def row (b : Limb) : Row := (b.filter (· ≠ 0)).map Multiset.card
def tag (b : Limb) : Tag := (label b,row b)
def star (p : ℕ) : Star := Multiset.replicate p ()
def limb (a : Tag) : Limb := Multiset.replicate a.1 0 + a.2.map star

lemma split_null {α : Type} [Zero α] [DecidableEq α] (s : Multiset α) :
    Multiset.replicate (s.count 0) 0 + s.filter (· ≠ 0) = s := by
  rw [←Multiset.filter_eq']
  exact Multiset.filter_add_not _ _

lemma star_card (s : Star) : star s.card=s :=
  (Multiset.eq_replicate_of_mem fun _ _ => Subsingleton.elim _ _).symm

lemma limb_tag (b : Limb) : limb (tag b) = b := by
  change Multiset.replicate (b.count 0) 0 + ((b.filter (· ≠ 0)).map Multiset.card).map star=b
  rw [Multiset.map_map,show (star ∘ Multiset.card : Star → Star)=id from funext star_card,
      Multiset.map_id,split_null]

theorem tag_injective : Function.Injective tag :=
  Function.LeftInverse.injective limb_tag

lemma tag_nil : tag 0=(0,0) := by simp [tag,label,row]

lemma row_pos (b : Limb) (p : ℕ) (h : p ∈ row b) : 0<p := by
  obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp h
  exact Multiset.card_pos.mpr (Multiset.mem_filter.mp ht).2

lemma total_size (b : Limb) : label b + (row b).card = b.card := by
  simpa [label,row] using congrArg Multiset.card (split_null b)

def active (s : Side) : Side := s.filter (· ≠ 0)
def leaves (s : Side) : ℕ := s.count 0
def children (s : Side) : Side := s.filter fun b => row b ≠ 0
def direct (s : Side) : Row := ((active s).filter fun b => row b=0).map label
def tips (s : Side) : Row := (s.map row).sum
def terminals (s : Side) : Row := direct s + tips s
def zeroRows (s : Side) : Multiset Row :=
  ((children s).filter fun b => label b=0).map row
def positive (s : Side) : Multiset Tag :=
  ((children s).filter fun b => label b≠0).map tag
def childData (s : Side) := (children s).map tag

lemma nil_row : row 0=0 := by simp [row]

lemma child_active {s : Side} {b : Limb} (h : b ∈ children s) : b ∈ active s := by
  obtain ⟨hb,hne⟩ := Multiset.mem_filter.mp h
  exact Multiset.mem_filter.mpr ⟨hb,by rintro rfl; exact hne nil_row⟩

lemma children_active (s : Side) : children (active s) = children s := by
  unfold children active
  rw [Multiset.filter_filter]
  have p : (fun b : Limb => row b ≠ 0 ∧ b ≠ 0) = (fun b : Limb => row b≠0) := by
    funext b
    exact propext ⟨And.left,fun h => ⟨h,by rintro rfl; exact h nil_row⟩⟩
  simp only [p]

lemma split_active (s : Side) :
    (active s).filter (fun b => row b=0) + children s = active s := by
  have h := Multiset.filter_add_not (fun b : Limb => row b=0) (active s)
  rw [←children_active s]
  exact h

lemma simple_eq {b : Limb} (h : row b=0) : b=Multiset.replicate (label b) 0 := by
  simpa [limb,tag,h] using (limb_tag b).symm

lemma active_decomp (s : Side) :
    (direct s).map (fun k => Multiset.replicate k (0:Star)) + children s = active s := by
  refine Eq.trans ?_ (split_active s)
  apply congrArg (· + children s)
  unfold direct
  rw [Multiset.map_map]
  refine Eq.trans ?_ (Multiset.map_id _)
  exact Multiset.map_congr rfl fun a ha => (simple_eq (Multiset.mem_filter.mp ha).2).symm

lemma split_children (s : Side) :
    (zeroRows s).map (Prod.mk 0) + positive s = childData s := by
  have h := congrArg (Multiset.map tag) (Multiset.filter_add_not (fun b => label b=0) (children s))
  rw [Multiset.map_add] at h
  unfold childData
  refine Eq.trans ?_ h
  apply congrArg (· + positive s)
  rw [zeroRows,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro b hb
  exact Prod.ext (Multiset.mem_filter.mp hb).2.symm rfl

lemma tips_eq (s : Side) : tips s = ((childData s).map Prod.snd).sum := by
  have h := congrArg (fun a : Side => (a.map row).sum) (Multiset.filter_add_not (fun b => row b=0) s)
  rw [Multiset.map_add,Multiset.sum_add] at h
  have z : (((s.filter fun b => row b=0).map row)).sum=0 := by
    apply Multiset.sum_eq_zero
    intro c hc
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hc
    exact (Multiset.mem_filter.mp hb).2
  rw [z,zero_add] at h
  unfold tips childData
  rw [Multiset.map_map]
  exact h.symm

theorem active_from (s t : Side) (hd : childData s=childData t)
    (he : terminals s=terminals t) : active s=active t := by
  have hc : children s=children t := Multiset.map_injective tag_injective hd
  rw [terminals,terminals,tips_eq,tips_eq,hd] at he
  rw [←active_decomp s,←active_decomp t,hc,add_right_cancel he]

end D7.Trunk
