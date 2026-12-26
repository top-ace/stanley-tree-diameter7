import D7.CumulantTrace

/-! # Isolating a maximal pole at a chosen root -/
noncomputable section
open scoped Classical
namespace D7.Pole
open Trunk Deck

lemma shift_count (h k : ℕ) (L : Row) :
    (L.map (h+·)).count k=if h≤k then L.count (k-h) else 0 := by
  by_cases t : h≤k
  · rw [ite_eq_left t]
    conv => lhs; lhs; rw [←Nat.add_sub_of_le t]
    exact Multiset.count_map_eq_count' _ L (fun _ _ e => Nat.add_left_cancel e) _
  rw [ite_eq_right t]
  apply Multiset.count_eq_zero.mpr
  intro hx
  obtain ⟨i,_,e⟩ := Multiset.mem_map.mp hx
  omega

lemma inject {h : ℕ} (hp : 0<h) {A B : Row} (len : A.card=B.card)
    (e : expo h A A=expo h B B) : A=B := by
  apply Multiset.ext.mpr
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have u := congrFun e i
    rw [expo,expo,shift_count,shift_count,len] at u
    by_cases t : h ≤ i
    · rw [ite_eq_left t,ite_eq_left t,ih (i-h) (by omega)] at u
      omega
    rw [ite_eq_right t,ite_eq_right t] at u
    omega

def atom (v : Vector) := observe (fun t => if t=v then 1 else 0)

lemma atom_term (v : Vector) (h : ℕ) (L P : Row) :
    atom v (term h L P)=if expo h L P=v then 1 else 0 := see _ _

def Regular (j : ℕ) (a : Tag) := 0<a.1 ∧ valid a.2 ∧ a.2.card=j
def Layer (j : ℕ) (S : Bag) := ∀ a ∈ S, Regular j a

def Below (d : Tag) (a : Tag) :=
  if a.1=d.1 then a.2.count d.1≤d.2.count d.1
  else a.2.count d.1<d.2.card+d.2.count d.1

variable {a d : Tag} {j : ℕ} {P : Row}

lemma cap_excludes (rd : Regular j d) (below : Below d a) (vp : valid P)
    (lt : P.card<j) : expo a.1 a.2 P≠expo d.1 d.2 d.2 := by
  intro same
  have eq := congrFun same d.1
  rw [top_root _ _ rd.2.1,rd.2.2] at eq
  unfold Below at below
  split at below
  next r =>
    rw [r,top_root _ _ vp] at eq
    omega
  next r =>
    have e := other_root a.2 P (Ne.symm r)
    rw [rd.2.2] at below
    omega

lemma cap_identifies (rd : Regular j d) (ra : Regular j a) (below : Below d a)
    (e : expo a.1 a.2 a.2=expo d.1 d.2 d.2) : a=d := by
  by_cases r : a.1=d.1
  · rw [r] at e
    exact Prod.ext r (inject rd.1 (ra.2.2.trans rd.2.2.symm) e)
  have z := congrFun e d.1
  rw [top_root _ _ rd.2.1] at z
  rw [Below,ite_eq_right r] at below
  have u := other_root a.2 a.2 (Ne.symm r)
  omega

def Laws (K : ℕ → Row → Laurent) := ∀ h, 0<h → Kernel h (K h)

lemma isolated {K : ℕ → Row → Laurent} (law : Laws K) (len : 2≤j)
    (rd : Regular j d) (ra : Regular j a) (below : Below d a) :
    atom (expo d.1 d.2 d.2) (K a.1 a.2) = if a=d then sign j else 0 := by
  have p := ra.2.2
  have vanish (P : Row) (v : valid P) (l : P.card<j) :
      atom (expo d.1 d.2 d.2) (term a.1 a.2 P)=0 := by
    rw [atom_term,ite_eq_right (cap_excludes rd below v l)]
  have u : Blind a.1 a.2 (atom (expo d.1 d.2 d.2)) :=
    fun P v _ _ l => vanish P v (l.trans_eq p)
  have nul : valid ({a.2.sum}:Row) := by
    intro i hi
    rw [Multiset.mem_singleton.mp hi]
    exact valid_sum ra.2.1 (Multiset.card_pos.mp (by omega))
  rw [(law _ ra.1).read ra.2.1 (by omega) u,block,vanish _ nul (by simp;omega),mul_zero,add_zero,
      single,atom_term,p]
  by_cases e : a=d
  · subst a; simp
  rw [ite_eq_right e,ite_eq_right (fun k => e (cap_identifies rd ra below k)),mul_zero]

end D7.Pole
