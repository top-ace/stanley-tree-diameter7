import D7.StarBranch

/-!
# The common scaling factors are known from the type list

The extra cost of a zero centre is kept separate. It is not assumed
that the number of zero centres agrees before classification.
-/

noncomputable section
namespace D7.Hub
open Trunk

def nullity (i : ℕ) : ℕ := if i=0 then 1 else 0
def costList (m : Multiset Kind) := (m.map fun a => a.2+nullity a.2).sum

lemma cost_add (m n : Multiset Kind) : costList (m+n)=costList m+costList n := by
  simp [costList]

lemma limb_cost (b : Limb) :
    costList (State.below 2 b)+(if b=0 then 1 else 0) = cost (tag b) := by
  have hr : costList ((row b).map tipType) = (row b).sum := by
    apply congrArg Multiset.sum
    rw [Multiset.map_map]
    refine Eq.trans ?_ (Multiset.map_id _)
    apply Multiset.map_congr rfl
    intro i hi
    simp [tipType,nullity,(row_pos b i hi).ne']
  rw [branch_level,cost_add,hr]
  by_cases h : b=0
  · subst b
    simp [costList,cost,leavesBelow,tag_nil,nil_row]
  simp [h,costList,cost,leavesBelow,childType,nullity,tag,add_right_comm]
  rfl

lemma total_charge (s : Side) :
    costList (State.types (n:=2) s)=charge s+nullity (leaves s) := by
  have a : costList (s.map fun b : Limb => State.below 2 b).sum + leaves s=charge s := by
    induction s using Multiset.induction_on with
    | empty => simp [leaves,charge,costList]
    | cons b s h =>
      have hf : leaves (b ::ₘ s)=(if b=0 then 1 else 0) + leaves s := by
        by_cases hb : b=0 <;> simp [leaves,hb,add_comm,eq_comm]
      rw [Multiset.map_cons,Multiset.sum_cons,cost_add,hf,add_add_add_comm,limb_cost,h]
      simp [charge]
  change costList (State.label (n:=2) s ::ₘ (s.map fun b : Limb => State.below 2 b).sum)=_
  rw [side_level,←Multiset.singleton_add,cost_add,←a]
  simp [costList,centreType,add_assoc,add_left_comm,add_comm]

def bareCount (s t : Side) := nullity (leaves s)+nullity (leaves t)

variable {s r p q : Side}

theorem charge_invariant (m : Match s r p q) :
    charge s+charge r+bareCount s r=charge p+charge q+bareCount p q := by
  have h := congrArg costList m.types
  rw [cost_add,cost_add,total_charge,total_charge,total_charge,total_charge] at h
  unfold bareCount
  omega

variable {R : Type} [CommRing R] (y : ℕ → R)

def rate (h : ℕ) := if h=0 then 1 else y h
def massList (m : Multiset Kind) := (m.map fun a => rate y a.2).prod
def localMass (b : Limb) := rate y (label b) * base y (row b)
def unheaded (s : Side) := (s.map (localMass y)).prod
def mass (s : Side) := rate y (leaves s) * unheaded y s

lemma mass_add (m n : Multiset Kind) :
    massList y (m+n)=massList y m*massList y n := by simp [massList]

lemma limb_mass (b : Limb) : massList y (State.below 2 b)=localMass y b := by
  have hr : massList y ((row b).map tipType) = base y (row b) := by
    apply congrArg Multiset.prod
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun i hi => ite_eq_right (row_pos b i hi).ne'
  rw [branch_level,mass_add,hr]
  by_cases h : b=0
  · subst b
    simp [massList,localMass,label,rate]
  simp [h,massList,localMass,childType,tag]

lemma types_mass (s : Side) : massList y (State.types (n:=2) s)=mass y s := by
  have e : massList y (s.map fun b : Limb => State.below 2 b).sum=unheaded y s := by
    induction s using Multiset.induction_on with
    | empty => simp [unheaded,massList]
    | cons b s h =>
      rw [Multiset.map_cons,Multiset.sum_cons,mass_add,limb_mass,h]
      simp [unheaded]
  change massList y (State.label (n:=2) s ::ₘ (s.map fun b : Limb => State.below 2 b).sum)=_
  rw [side_level,←Multiset.singleton_add,mass_add,e]
  simp [massList,centreType,mass]

theorem mass_invariant (m : Match s r p q) :
    mass y s * mass y r=mass y p * mass y q := by
  rw [←types_mass,←types_mass,←types_mass,←types_mass,←mass_add,←mass_add,m.types]

variable [IsDomain R]

lemma mass_ne (h : ∀ i, i≠0 → y i≠0) (s : Side) : mass y s ≠ 0 := by
  rw [←types_mass,massList]
  apply Multiset.prod_ne_zero
  intro he
  obtain ⟨v,_,hv⟩ := Multiset.mem_map.mp he
  by_cases hz : v.2=0
  · simp [rate,hz] at hv
  exact h v.2 hz (by simpa only [rate,ite_eq_right hz] using hv)

theorem normalized (m : Match s r p q) (hc : bareCount s r=bareCount p q)
    {t : R} (ht : t≠0) (u : R) :
    combine t u y (arm t u y s) (arm t u y r)=combine t u y (arm t u y p) (arm t u y q) := by
  have e := congrArg (total (moved t u y)) m.cuts
  rw [whole_formula,whole_formula] at e
  have h := charge_invariant m
  rw [hc] at h
  rw [add_right_cancel h] at e
  exact mul_left_cancel₀ (pow_ne_zero _ ht) e

end D7.Hub
