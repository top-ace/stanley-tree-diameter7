import D7.StateHigh

/-!
# Removing the known factors from the highest y coefficient

The ordinary factors at positive terminals are determined by the
positive row packets. The remaining powers of x and z depend only
on the original labels of positive vertices in the twice-pruned tree.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable (x z a : ℚ)

def positiveMass (s : Side) :=
  x*z^Trunk.leaves s * ((positive s).map fun p => x*z^p.1).prod

def terminalMass (l : Multiset Tag) := (l.map fun p => terminalProd x z p.2).prod
def darkMass (c : Row) := x*terminalProd x z c + a
def darkFactors (l : Multiset Row) := (l.map (darkMass x z a)).prod

lemma positive_size {s : Side} {p : Tag} (hp : p ∈ positive s) : 0 < p.2.card := by
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hp
  exact Multiset.card_pos.mpr (Multiset.mem_filter.mp (Multiset.mem_filter.mp hb).1).2

lemma flipped_base_zero (s : Side) :
    flippedBase x z 0 s =
      ((positive s).map fun p => x*z^p.1).prod * terminalMass x z (packet s) := by
  have e : (positive s).map (flippedLit x z 0) =
      (positive s).map (fun p => x*z^p.1 * terminalProd x z p.2) :=
    Multiset.map_congr rfl fun p hp => by
      simp only [flippedLit,zero_pow (positive_size hp).ne',zero_add]
  rw [flippedBase,e,Multiset.prod_map_mul,terminalMass,packet,Multiset.map_cons,
    Multiset.prod_cons,Multiset.map_map]
  simp only [Function.comp_def]
  ring

lemma dark_selected_zero (s : Side) :
    ((zeroRows s).map (flippedDark x z a 0 1)).prod = darkFactors x z a (zeroRows s) := by
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro c hc
  simp [flippedDark,zero_pow (zero_size hc).ne',darkMass,terminalProd,Multiset.map_const']

lemma flipped_regular {s : Side} (hs : 0 < effective s) :
    flipped x z a 0 s =
      positiveMass x z s * terminalMass x z (packet s) * darkFactors x z a (zeroRows s) := by
  rw [flipped,zero_pow hs.ne',zero_mul,zero_add,flipped_base_zero,dark_selected_zero,
    positiveMass]
  ring

lemma positiveMass_eq {s t u w : Side} (m : Match s t u w) (h : bothLit s t) :
    positiveMass x z s * positiveMass x z t = positiveMass x z u * positiveMass x z w := by
  obtain ⟨hu,hw⟩ := (recognize m).mp h
  have he := congrArg (fun l => ((l.filter fun k : Kind => k.2 ≠ 0).map
    (fun k => x*z^k.2)).prod) m.interior
  have hf {v : Side} (hv : Trunk.leaves v ≠ 0) :
      (({centreType v} : Multiset Kind).filter fun k => k.2 ≠ 0) = {centreType v} :=
    Multiset.filter_eq_self.mpr (by simp [centreType,hv])
  simp only [inner,centres,allChildren,Multiset.map_add,Multiset.filter_add,
    hf h.1,hf h.2,hf hu,hf hw,positive_types,Multiset.prod_add,Multiset.map_singleton,
    Multiset.prod_singleton,Multiset.map_map,Function.comp_def,childType] at he
  rw [positiveMass,positiveMass,positiveMass,positiveMass,mul_mul_mul_comm,
    mul_mul_mul_comm (x*z^Trunk.leaves u)]
  exact he

lemma rational_prod_pos {α : Type} (l : Multiset α) (f : α → ℚ)
    (h : ∀ a ∈ l, 0 < f a) : 0 < (l.map f).prod := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    rw [Multiset.map_cons,Multiset.prod_cons]
    exact mul_pos (h a (Multiset.mem_cons_self _ _))
      (ih (fun b hb => h b (Multiset.mem_cons_of_mem hb)))

lemma positiveMass_pos (hx : 0 < x) (hz : 0 < z) (s : Side) : 0 < positiveMass x z s :=
  mul_pos (by positivity) (rational_prod_pos _ _ (by intros; positivity))

lemma terminalMass_pos (hx : 0 < x) (hz : 0 < z) (l : Multiset Tag) :
    0 < terminalMass x z l := by
  apply rational_prod_pos
  intro p _
  apply rational_prod_pos
  intro i _
  positivity

end D7.State

