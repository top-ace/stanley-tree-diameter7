import D7.PolePacket

/-! # The largest numerator in a shift with just one contributing root -/
noncomputable section
open scoped Classical
namespace D7.Pole
open Trunk Deck Symbol

def oneRoot (A B : Bag) (h : ℕ) := ∀ a ∈ A+B, a.1=h
def highest (A B : Bag) (N : ℕ) :=
  (∃ a∈A+B, a.2.sum=N) ∧ ∀ a∈A+B, a.2.sum≤N

lemma has_highest {A B : Bag} (n : A+B ≠ 0) : ∃ N, highest A B N := by
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero n
  obtain ⟨b,hb,m⟩ := Finset.exists_max_image (A+B).toFinset (fun a => a.2.sum)
    ⟨a,Multiset.mem_toFinset.mpr ha⟩
  exact ⟨_,⟨b,Multiset.mem_toFinset.mp hb,rfl⟩,fun _ hc => m _ (Multiset.mem_toFinset.mpr hc)⟩

def full (h d : ℕ) (L : Row) := b h*(L.map b).prod*y (h+L.sum+d)

lemma full_eq (h d : ℕ) (L : Row) : y d*block h (d ::ₘ L)=full h d L := by
  rw [block_eq,Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,
    show h+(d+L.sum)=h+L.sum+d by omega,full]
  linear_combination (b h*(L.map b).prod*y (h+L.sum+d))*(yb d)

variable {j h d t N : ℕ} {L : Row} {A B : Bag}

lemma high_term {P : Row} (_hd : 0<d) (high : h+L.sum+d≤t)
    (hp : P.sum=(d ::ₘ L).sum) (ht : ∀ i∈P, i < (d ::ₘ L).sum ∨ h+L.sum+d<t) :
    proj t 1 (y d*term h (d ::ₘ L) P)=0 := by
  have miss : t∉P.map (h+·) := by
    intro e
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp e
    have c := ht i hi
    have b := Multiset.le_sum_of_mem hi
    rw [hp,Multiset.sum_cons] at b
    rw [Multiset.sum_cons] at c
    omega
  rw [proj_term_mul,ite_eq_right]
  rw [Pi.add_apply,basis,expo,Multiset.count_eq_zero.mpr miss,Multiset.count_cons]
  split_ifs <;> omega

lemma high_S (hh : 0<h) (hd : 0<d) (v : valid L) (big : 0<L.card)
    (high : h+L.sum+d≤t) :
    proj t 1 (S d h L)=if h+L.sum+d=t then (L.card+1) • full h d L else 0 := by
  let q := (proj t 1).comp (AddMonoidHom.mulLeft (y d))
  have he : (d ::ₘ L).card=L.card+1 := Multiset.card_cons ..
  have w := valid_add v hd
  have van (P : Row) (vp : valid P) (hp : P.sum=(d ::ₘ L).sum) (num : 1<P.card) :
      q (term h (d ::ₘ L) P)=0 :=
    high_term hd high hp (fun _ m => .inl ((taller vp num m).trans_eq hp))
  have z := read_L (kernel h hh) w (by omega) q (fun P p e n _ => van P p e n)
  rw [single,van _ w rfl (by omega),smul_zero,zero_add,he] at z
  change q (K h (d ::ₘ L))=_
  rw [z]
  change (L.card+1) • proj t 1 (y d*block h (d ::ₘ L))=_
  split
  next e =>
    rw [block,proj_term_mul,ite_eq_left,←block,full_eq]
    have t1 : t∉d ::ₘ L := by
      intro m
      have k := Multiset.le_sum_of_mem m
      rw [Multiset.sum_cons] at k
      omega
    rw [Pi.add_apply,basis,ite_eq_right (by omega),expo,Multiset.map_singleton,
      Multiset.sum_cons,show h+(d+L.sum)=t by omega,Multiset.count_singleton_self,
      ite_eq_right (by omega),Multiset.count_eq_zero.mpr t1]
    simp
  next e =>
    rw [block,high_term hd high (Multiset.sum_singleton _) (fun _ _ => .inr (lt_of_le_of_ne high e)),smul_zero]

def highPart (h d N r : ℕ) (L : Row) :=
  if h=r ∧ L.sum=N then full h d L else 0

lemma Packet.at_high (p : Packet j A B) (hh : oneRoot A B h) (m : highest A B N)
    (hd : 0<d) (lt : h+N+d≤t) :
    proj t 1 (out d A B)=if h+N+d=t then
      (j+1) • FD.delta A B (highPart h d N) else 0 := by
  have step (T : Bag) (ht : ∀ a∈T, a∈A+B) :
      proj t 1 (FD.total T (S d))=
        if h+N+d=t then (j+1) • FD.total T (highPart h d N) else 0 := by
    induction T using Multiset.induction_on with
    | empty => simp [FD.total]
    | cons a T ih =>
      have g := ht a (Multiset.mem_cons_self ..)
      obtain ⟨pos,v,l⟩ := p.layer a g
      have ah := hh a g
      have z := m.2 a g
      have lj := p.pos
      rw [FD.total_cons,FD.total_cons,map_add,ih (fun _ hi => ht _ (Multiset.mem_cons_of_mem hi)),
        hh a g,high_S (by omega) hd v (by omega) (by omega),highPart,l]
      split_ifs <;> first | omega | simp
  rw [out,FD.delta,map_sub,step A (fun _ ha => Multiset.mem_add.mpr (.inl ha)),
    step B (fun _ ha => Multiset.mem_add.mpr (.inr ha))]
  split <;> simp [FD.delta,mul_sub]

end D7.Pole
