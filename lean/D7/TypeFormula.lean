import D7.Trunk

/-!
# Recovering the two omitted layers

A type with first coordinate zero is a terminal, provided each side
reaches depth three. Removing those types and the known child types
leaves precisely the two centre types. This avoids assuming that
the centre labels or their orientation have already been recovered.
-/

noncomputable section
open scoped Classical
namespace D7.Trunk
open Edges State

abbrev Kind := ℕ × ℕ
def centreType (s : Side) : Kind := ((active s).card,leaves s)
def childType (a : Tag) : Kind := (a.2.card,a.1)
def tipType (p : ℕ) : Kind := (0,p)

lemma tipType_inj : Function.Injective tipType := fun _ _ h => congrArg Prod.snd h

lemma shape_level (b : Limb) : State.label (n:=1) b=childType (tag b) := by
  change ((b.filter fun t => t.card ≠ 0).card,(b.filter fun t => t.card=0).card) = _
  simp [childType,tag,row,Trunk.label,Multiset.filter_eq']

lemma side_level (s : Side) : State.label (n:=2) s=centreType s := by
  change ((s.filter fun t => t.card ≠ 0).card,(s.filter fun t => t.card=0).card) = _
  simp [centreType,active,Trunk.leaves,Multiset.filter_eq']

lemma bottom (s : Star) :
    below 1 s = if s=0 then 0 else {tipType s.card} := by
  change (if s.card=0 then 0 else State.label (n:=0) s ::ₘ (s.map (below 0)).sum) = _
  have h : (s.map (below 0)).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro y hy
    obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hy
    rfl
  have t : State.label (n:=0) s=(0,s.card) := by
    change ((s.filter fun _ => (0:ℕ)≠0).card,(s.filter fun _ => (0:ℕ)=0).card) = _
    have e : (s.filter fun _ => (0:ℕ)≠0)=0 :=
      Multiset.eq_zero_of_forall_notMem fun _ hh => (Multiset.mem_filter.mp hh).2 rfl
    have g : (s.filter fun _ => (0:ℕ)=0)=s := Multiset.filter_eq_self.mpr (fun _ _ => rfl)
    rw [e,g,Multiset.card_zero]
  simp [h,t,tipType]

lemma row_sum (b : Limb) : (b.map fun a : Star => below 1 a).sum = (row b).map tipType := by
  induction b using Multiset.induction_on with
  | empty => simp [row]
  | cons t b ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,bottom]
    by_cases h : t=0 <;> simp [row,h,Multiset.singleton_add]

lemma branch_level (b : Limb) :
    below 2 b = (if b=0 then 0 else {childType (tag b)}) + (row b).map tipType := by
  change (if b.card=0 then 0 else State.label (n:=1) b ::ₘ (b.map fun a : Star => below 1 a).sum) = _
  by_cases h : b=0
  · subst b; simp [nil_row]
  simp [h,shape_level,row_sum,Multiset.singleton_add]

lemma side_sum (s : Side) : (s.map fun a : Limb => below 2 a).sum =
    (active s).map (childType ∘ tag) + (tips s).map tipType := by
  induction s using Multiset.induction_on with
  | empty => simp [active,tips]
  | cons b s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,branch_level,ih]
    by_cases h : b=0 <;> simp [active,tips,h,Multiset.singleton_add,add_assoc,add_left_comm,add_comm]

lemma split_types (s : Side) :
    (active s).map (childType ∘ tag) = (direct s).map tipType + (childData s).map childType := by
  have h := congrArg (Multiset.map (childType ∘ tag)) (split_active s).symm
  rw [Multiset.map_add] at h
  simp only [direct,childData,Multiset.map_map]
  refine h.trans (congrArg (· + (children s).map (childType ∘ tag)) ?_)
  apply Multiset.map_congr rfl
  intro b hb
  simp [childType,tag,tipType,(Multiset.mem_filter.mp hb).2]

theorem type_formula (s : Side) : types (n:=2) s =
    {centreType s} + (childData s).map childType + (terminals s).map tipType := by
  change State.label (n:=2) s ::ₘ (s.map fun a : Limb => below 2 a).sum = _
  rw [side_level,side_sum,split_types,terminals,Multiset.map_add,←Multiset.singleton_add]
  ac_rfl

lemma deep_nonzero {s : Side} (h : children s≠0) : s≠0 ∧ active s≠0 := by
  obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero h
  have h' := child_active hb
  exact ⟨by rintro rfl; simp [children] at h,fun e => by rw [e] at h'; exact Multiset.notMem_zero b h'⟩

lemma centre_positive {s : Side} (h : children s≠0) : 0<(centreType s).1 :=
  Multiset.card_pos.mpr (deep_nonzero h).2

def keepTips (t : Multiset Kind) := t.filter fun a => a.1=0

lemma select_tips {s : Side} (h : children s≠0) :
    keepTips (types (n:=2) s) = (terminals s).map tipType := by
  have h1 : (centreType s).1 ≠ 0 := (centre_positive h).ne'
  have h2 : keepTips ((childData s).map childType) = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro t ht
    obtain ⟨hm,hz⟩ := Multiset.mem_filter.mp ht
    obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp hm
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hr
    exact (Multiset.mem_filter.mp hb).2 (Multiset.card_eq_zero.mp hz)
  have h3 : keepTips ((terminals s).map tipType)=(terminals s).map tipType := by
    apply Multiset.filter_eq_self.mpr
    intro t ht
    obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp ht
    rfl
  rw [type_formula,keepTips,Multiset.filter_add,Multiset.filter_add]
  unfold keepTips at h2 h3
  rw [h2,h3]
  simp [h1]

end D7.Trunk
