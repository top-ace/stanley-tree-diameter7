import D7.EulerLog

/-!
# Two product rules for a first differing selection

The unjoined branch product is read in order j. The additional factor
for the branch joining its parent starts at order j+1.
-/
noncomputable section
open PowerSeries
namespace D7.FD
open Trunk Deck

variable {R : Type} [CommRing R]

def pool (A : Bag) (f : ℕ → Row → R⟦X⟧) :=
  (A.map fun a => f a.1 a.2).prod

def delta (A B : Bag) (F : ℕ → Row → R) := total A F-total B F

lemma pool_cons (F : ℕ → Row → R⟦X⟧) (a : Tag) (A : Bag) :
    pool (a ::ₘ A) F=F a.1 a.2*pool A F := by simp [pool]

lemma pool_add (F : ℕ → Row → R⟦X⟧) (A B : Bag) :
    pool (A+B) F=pool A F*pool B F := by simp [pool]

variable {A B : Bag} {F : ℕ → Row → R⟦X⟧} {j : ℕ}

lemma pool_const (h : ∀ i, UnitAt (F i)) (A : Bag) : constantCoeff (pool A F)=1 := by
  induction A using Multiset.induction_on with
  | empty => simp [pool]
  | cons a A ih => rw [pool_cons,map_mul,h _ _,ih,mul_one]

lemma pool_D (h : ∀ i, UnitAt (F i)) (A : Bag) :
    D (pool A F)=total A (fun i s => D (F i s)) := by
  induction A using Multiset.induction_on with
  | empty => simp [pool,total,D,E]
  | cons a A ih => rw [pool_cons,D_mul (h _ _) (pool_const h A),ih,total_cons]

theorem cut_transfer [IsDomain R] [CharZero R]
    (reg : ∀ i, Regular (F i)) (h : ∀ i, UnitAt (F i)) (e : Below j A B) :
    X^j ∣ pool A F-pool B F ∧
    (j:R)*coeff j (pool A F-pool B F) =
      delta (slice j A) (slice j B) (fun i => top fun c => D (F i c)) := by
  have t := transfer (F:=fun i s => D (F i s)) (fun i => (reg i).logarithmic (h i)) e
  rw [←pool_D h,←pool_D h] at t
  have s := D_low (pool_const h A) (pool_const h B) t.1
  exact ⟨s,(D_coeff (pool_const h A) (pool_const h B) s t.1).trans t.2⟩

def join (g : Row → R⟦X⟧) (c : Row) := 1+X*g c
def rate (g : Row → R⟦X⟧) (c : Row) := (g c+E (g c))*inv1 (join g c)

lemma join_unit (g : Row → R⟦X⟧) : UnitAt (join g) := fun _ => by simp [join]

lemma join_D (g : Row → R⟦X⟧) (c : Row) : D (join g c)=X*rate g c := by
  have h : E (join g c)=X*(g c+E (g c)) := by
    simp [join,E,Derivation.leibniz]; ring
  rw [D,h,rate,mul_assoc]

variable {g : Row → R⟦X⟧}

lemma Regular.joined (h : Regular g) : Regular (join g) :=
  (const_reg 1).add (h.scale X)

lemma Regular.rate (h : Regular g) : Regular (rate g) :=
  h.joined.quot (h.add h.euler) (join_unit g)

lemma top_joined (h : Regular g) (L : Row) :
    top (join g) L=if L=0 then 1 else 0 := by
  by_cases z : L=0
  · subst L
    rw [top,empty,Multiset.card_zero,coeff_zero_eq_constantCoeff,join_unit g,ite_eq_left rfl]
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero z
  obtain ⟨c,hc⟩ := Multiset.exists_cons_of_mem hi
  rw [ite_eq_right z,top]
  unfold join
  rw [plus,scalar]
  have d : X^(L.card+1) ∣ X*diff L g 0 := by
    rw [pow_succ']
    exact mul_dvd_mul (dvd_refl _) (h L 0)
  have t : diff L (fun _ => (1:R⟦X⟧)) 0=0 := by
    rw [hc,step]; exact sub_self _
  rw [t,zero_add,X_pow_dvd_iff.mp d _ (by omega)]

lemma rate_top (h : Regular g) (L : Row) :
    top (rate g) L=(L.card+1:R)*top g L := by
  have e : (fun c => join g c*rate g c)=(fun c => g c+E (g c)) := by
    funext c
    rw [rate,mul_left_comm,mul_inv (join_unit g c),mul_one]
  have t := congrFun (top_mul h.joined h.rate) L
  rw [e,conv,parts,Multiset.map_cons,Multiset.sum_cons] at t
  have z : ((L.antidiagonal.filter (fun p => p.1≠0)).map
      (fun p => top (join g) p.1 * top (rate g) p.2)).sum=0 := by
    apply Multiset.sum_eq_zero
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp ha
    rw [top_joined h,ite_eq_right (Multiset.mem_filter.mp hp).2,zero_mul]
  rw [z,add_zero,top_joined h,ite_eq_left rfl,one_mul] at t
  rw [←t,top,plus,map_add,E_diff,E_coeff,top]
  ring

end D7.FD
