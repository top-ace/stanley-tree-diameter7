import D7.CumulantDerivative

/-! # Incidence cancellation and the impossibility of a reduced relation -/
noncomputable section
namespace D7.Pole
open Trunk Deck

def linearPart (j h t : ℕ) (a : Tag) :=
  if h=a.1 then sign j*((a.2.count (t-h):ℚ)-a.2.count t) else 0

lemma linear_count (A : Bag) (j h t : ℕ) :
    sumOn A (linearPart j h t)=sign j*(((incidence A).count (h,t-h):ℚ)-(incidence A).count (h,t)) := by
  have term (r i : ℕ) (c : Row) :
      (c.map (Prod.mk r)).count (h,i)=if h=r then c.count i else 0 := by
    by_cases z : h=r
    · subst r
      rw [ite_eq_left rfl]
      exact Multiset.count_map_eq_count' _ c (fun _ _ e => (Prod.mk.inj e).2) _
    rw [ite_eq_right z,Multiset.count_eq_zero.mpr]
    intro e
    obtain ⟨a,_,e⟩ := Multiset.mem_map.mp e
    exact z (Prod.mk.inj e).1.symm
  induction A using Multiset.induction_on with
  | empty => simp [sumOn,incidence]
  | cons a A ih =>
    rw [sumOn,Multiset.map_cons,Multiset.sum_cons,←sumOn,ih,incidence,incidence,Multiset.cons_bind,
      Multiset.count_add,Multiset.count_add,term,term,linearPart]
    split <;> push_cast <;> ring

variable {j h s : ℕ} {A B : Bag} {K : ℕ → Row → Laurent}

lemma Balance.detect (e : Balance j K A B) (diff : ∀ a∈A+B, A.count a≠B.count a)
    (ph : 0<h)
    (max : ∀ r, (r,pureRow j h)∈A+B → r≤s) (a : Tag) (ha : a∈A+B) :
    deriv h j (s+j*h) (K a.1 a.2)= linearPart j h (s+j*h) a+
      if a=(s,pureRow j h) then (j:ℚ) else 0 := by
  obtain ⟨p,v,l⟩ := e.lay a ha
  have lg := e.len
  have k := e.law a.1 p
  have hi : h<s+j*h := by have := Nat.mul_le_mul_right h lg;omega
  have z := e.clean diff ha
  unfold own at z
  by_cases eq : h=a.1
  · have ne : a≠(s,pureRow j h) := by
      intro he
      rw [←eq,he,pureRow,Multiset.count_replicate_self] at z
      omega
    rw [linearPart,ite_eq_left eq,ite_eq_right ne,add_zero,eq]
    exact own_deriv k v z l lg (by rwa [←eq])
  rw [linearPart,ite_eq_right eq,zero_add]
  by_cases b : a.2=pureRow j h
  · have ha' : (a.1,pureRow j h)∈A+B := by rw [←b]; exact ha
    rw [b,pure_values k (b ▸ v) lg ph eq (max _ ha') hi]
    exact if_congr (by rw [Prod.ext_iff]; simp [b]) rfl rfl
  rw [absent k v l lg eq b,ite_eq_right (fun z => b (congrArg Prod.snd z))]

theorem Balance.reduced (e : Balance j K A B) (diff : ∀ a∈A+B, A.count a≠B.count a)
    {d : Tag} (hd : d∈A+B) : False := by
  have ph := (e.lay d hd).1
  obtain ⟨r,hr⟩ := e.pure diff hd
  let roots := ((A+B).toFinset.image Prod.fst).filter fun u => (u,pureRow j d.1)∈A+B
  have mem (u : ℕ) (hu : (u,pureRow j d.1)∈A+B) : u∈roots :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,Multiset.mem_toFinset.mpr hu,rfl⟩,hu⟩
  let s := roots.max' ⟨r,mem _ hr⟩
  have hs : (s,pureRow j d.1)∈A+B := (Finset.mem_filter.mp (show s∈roots from Finset.max'_mem roots _)).2
  have hi : ∀ u, (u,pureRow j d.1)∈A+B → u≤s :=
    fun u hu => Finset.le_max' _ _ (mem u hu)
  have z := e.probe _ _ (e.detect diff ph hi)
  rw [sum_add,sum_add,sum_at,sum_at,linear_count,linear_count,e.i] at z
  have hp : (j:ℚ)≠0 := Nat.cast_ne_zero.mpr (by have := e.len;omega)
  exact diff _ hs (Nat.cast_injective (R:=ℚ) (mul_right_cancel₀ hp (add_left_cancel z)))

end D7.Pole
