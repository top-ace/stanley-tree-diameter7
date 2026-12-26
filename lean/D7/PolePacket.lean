import D7.PoleShift

/-! # A leading coefficient common to all shifts at a fixed root -/
noncomputable section
open scoped Classical
namespace D7.Pole
open Trunk Deck

def NoCommon (A B : Bag) := ∀ a∈A+B, A.count a≠B.count a

structure Packet (j : ℕ) (A B : Bag) : Prop where
  pos : 0<j
  layer : Layer j (A+B)
  diff : NoCommon A B
  nz : A+B≠0

structure Peak (A B : Bag) (h s : ℕ) : Prop where
  hit : ∃ a∈A+B, maximal h s a
  cap : ∀ a∈A+B, ceiling h s a

def out (d : ℕ) (A B : Bag) := FD.delta A B (S d)
def core (h s j : ℕ) (A B : Bag) := sign (j+1) • FD.delta A B (initial h s)

variable {A B : Bag} {j h s d : ℕ}

lemma peak_of {a : Tag} (ha : a∈A+B) : ∃ c, Peak A B a.1 c := by
  let W := ((A+B).toFinset.filter fun b => b.1=a.1)
  obtain ⟨b,hb,max⟩ := Finset.exists_max_image W (fun b => b.2.count a.1)
    ⟨a,Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ha,rfl⟩⟩
  obtain ⟨m,e⟩ := Finset.mem_filter.mp hb
  refine ⟨_,⟨b,Multiset.mem_toFinset.mp m,e,rfl⟩,?_⟩
  intro c hc k
  exact max _ (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hc,k⟩)

lemma Packet.hit (p : Packet j A B) : ∃ h s, Peak A B h s := by
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero p.nz
  exact ⟨_,peak_of ha⟩

lemma Packet.positive (p : Packet j A B) (k : Peak A B h s) : 0<h := by
  obtain ⟨a,ha,e,_⟩ := k.hit
  exact (p.layer _ ha).1.trans_eq e

lemma initial_detect {a c : Tag} (hd : 0<h) (m : maximal h s a) (x : Regular j a)
    (z : Regular j c) :
    atVec (-basis h+expo h a.2 a.2) (initial h s c.1 c.2)=if c=a then 1 else 0 := by
  rw [initial]
  by_cases e : c=a
  · subst c
    unfold maximal at m
    rw [ite_eq_left m,ite_eq_left rfl,raw,b,single,term,plus,at_unit,ite_eq_left rfl]
  rw [ite_eq_right e]
  split
  next g =>
    rw [raw,b,single,term,plus,at_unit,ite_eq_right]
    exact fun eq => e (Prod.ext (g.1.trans m.1.symm)
      (inject hd (z.2.2.trans x.2.2.symm) (add_left_cancel eq)))
  exact map_zero _

lemma Packet.nonzero (p : Packet j A B) (k : Peak A B h s) : core h s j A B≠0 := by
  obtain ⟨a,ha,m⟩ := k.hit
  let q := atVec (-basis h+expo h a.2 a.2)
  have step (T : Bag) (ht : ∀ c∈T, c∈A+B) : q (FD.total T (initial h s))=T.count a := by
    rw [FD.total,map_multiset_sum,Multiset.map_map]
    have f := sum_at T a 1
    rw [mul_one] at f
    refine Eq.trans ?_ f
    apply congrArg Multiset.sum
    exact Multiset.map_congr rfl (fun c hc =>
      initial_detect (p.positive k) m (p.layer a ha) (p.layer c (ht c hc)))
  rw [core]
  apply smul_ne_zero (sign_ne (by omega))
  intro e
  have t := congrArg q (sub_eq_zero.mp e)
  rw [step A (fun _ hc => Multiset.mem_add.mpr (.inl hc)),
    step B (fun _ hc => Multiset.mem_add.mpr (.inr hc))] at t
  exact p.diff _ ha (Nat.cast_injective (R:=ℚ) t)

lemma Packet.coefficient (p : Packet j A B) (k : Peak A B h s) (hd : 0<d)
    {n : ℤ} (lo : n≤lowest j s) :
    proj h n (out d A B)=if n=lowest j s then y (h+d)*core h s j A B else 0 := by
  have step (T : Bag) (ht : ∀ a∈T, a∈A+B) :
      proj h n (FD.total T (S d))=
        if n=lowest j s then y (h+d)*(sign (j+1) • FD.total T (initial h s)) else 0 := by
    induction T using Multiset.induction_on with
    | empty => simp [FD.total]
    | cons a T ih =>
      have g := ht a (Multiset.mem_cons_self ..)
      rw [FD.total_cons,FD.total_cons,map_add,shift_projection (p.layer a g) (k.cap a g)
        p.pos hd lo,ih (fun _ hi => ht _ (Multiset.mem_cons_of_mem hi))]
      split <;> simp [smul_add,mul_add]
  rw [out,FD.delta,map_sub,step A (fun _ ha => Multiset.mem_add.mpr (.inl ha)),
    step B (fun _ ha => Multiset.mem_add.mpr (.inr ha))]
  split <;> simp [core,FD.delta,smul_sub,mul_sub]

end D7.Pole
