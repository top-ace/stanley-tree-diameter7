import D7.PoleProjection

/-! # The most singular power of a marked shift at any contributing root -/
noncomputable section
open scoped Classical
namespace D7.Pole
open Trunk Deck Symbol

def S (d h : ℕ) (L : Row) := y d*K h (d ::ₘ L)
def lowest (j s : ℕ) : ℤ := -((j:ℤ)+1)-s
def raw (h : ℕ) (L : Row) := b h*single h L
def maximal (h s : ℕ) (a : Tag) := a.1=h ∧ a.2.count h=s
def initial (h s r : ℕ) (L : Row) := if r=h ∧ L.count h=s then raw h L else 0
def ceiling (h s : ℕ) (a : Tag) := a.1=h → a.2.count h≤s

lemma S_eq (d h : ℕ) (hp : 0<h) (L : Row) :
    S d h L=(L.card+1:Laurent)*R d h L := by
  rw [S,append_K h hp,mul_left_comm,←mul_assoc (y d),yb,one_mul]

lemma extra_single (d h : ℕ) (L : Row) :
    y d*single h (d ::ₘ L)=y (h+d)*raw h L := by
  have t : single h (d ::ₘ L)=block h {d}*single h L := by
    rw [single,single,block_term,Multiset.sum_singleton,Multiset.singleton_add]
  rw [t,block_eq,Multiset.map_singleton,Multiset.prod_singleton,Multiset.sum_singleton,raw]
  linear_combination (y (h+d)*b h*single h L)*(yb d)

variable {a : Tag} {h j d s : ℕ} {n : ℤ}

lemma app_root {P : Row} (v : valid P) (L : Row) :
    (basis d+expo h (d ::ₘ L) P) h=-(P.card:ℤ)-L.count h := by
  rw [Pi.add_apply,top_root _ _ v,Multiset.count_cons,basis]
  split_ifs <;> omega

lemma app_above {P : Row} (ne : h≠a.1) (l : a.2.card=j) :
    lowest j s < (basis d+expo a.1 (d ::ₘ a.2) P) h := by
  have t := other_root (d ::ₘ a.2) P ne
  have z := Multiset.count_le_card h a.2
  rw [Multiset.count_cons] at t
  rw [lowest,Pi.add_apply,basis]
  by_cases e : h=d <;> simp [e] at t z ⊢ <;> omega

lemma app_lead (v : Regular j a) (m : ceiling h s a) {P : Row} (hp : valid P)
    (card : P.card≤j+1) (l : n≤lowest j s)
    (e : (basis d+expo a.1 (d ::ₘ a.2) P) h=n) :
    n=lowest j s ∧ maximal h s a ∧ P.card=j+1 := by
  by_cases t : h=a.1
  · rw [←t,app_root hp] at e
    have b := m t.symm
    unfold lowest at *
    exact ⟨by omega,⟨t.symm,by omega⟩,by omega⟩
  have u := app_above (s:=s) (d:=d) (P:=P) t v.2.2
  omega

lemma valid_add {L : Row} (hl : valid L) (hd : 0<d) : valid (d ::ₘ L) := by
  intro i hi
  rcases Multiset.mem_cons.mp hi with rfl|k
  · exact hd
  exact hl _ k

lemma proj_term_mul (n : ℤ) (r : ℕ) (L P : Row) :
    proj h n (y d*term r L P) =
      if (basis d+expo r L P) h=n then y d*term r L P else 0 := by
  rw [term,y,plus,proj_unit]

lemma shift_projection (v : Regular j a) (m : ceiling h s a)
    (hj : 0<j) (hd : 0<d) (l : n≤lowest j s) :
    proj h n (S d a.1 a.2)=if n=lowest j s then
      sign (j+1) • (y (h+d)*initial h s a.1 a.2) else 0 := by
  let q := (proj h n).comp (AddMonoidHom.mulLeft (y d))
  have he : (d ::ₘ a.2).card=j+1 := by rw [Multiset.card_cons,v.2.2]
  have vanish (P : Row) (hp : valid P) (short : P.card<j+1) :
      q (term a.1 (d ::ₘ a.2) P)=0 := by
    change proj h n (y d*term _ _ _)=0
    rw [proj_term_mul,ite_eq_right (fun e => short.ne (app_lead v m hp short.le l e).2.2)]
  have w := valid_add v.2.1 hd
  have z := read_L (kernel a.1 v.1) w (by omega) q
    (fun P hp _ _ short => vanish P hp (short.trans_eq he))
  rw [block,vanish _ (pos_single w (by omega)) (by simp;omega),smul_zero,add_zero,he] at z
  change q (K _ _)=_
  rw [z]
  change sign (j+1) • proj h n (y d*term a.1 (d ::ₘ a.2) (d ::ₘ a.2))=_
  rw [proj_term_mul,initial]
  split
  next e =>
    obtain ⟨hn,⟨hr,hc⟩,_⟩ := app_lead v m w he.le l e
    rw [ite_eq_left hn,ite_eq_left ⟨hr,hc⟩,hr]
    exact congrArg (sign (j+1) • ·) (extra_single d h a.2)
  next e =>
    rw [smul_zero]
    split
    next hn =>
      rw [ite_eq_right (by
        rintro ⟨hr,hc⟩
        apply e
        rw [hr,app_root w,he,hc,hn,lowest,Nat.cast_succ]),mul_zero,smul_zero]
    rfl

end D7.Pole
