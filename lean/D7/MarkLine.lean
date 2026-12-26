import D7.PairEqual

/-! # Passing from one leading coefficient to the entire polynomial -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Deck Pole

def ExactLine (j : ℕ) (p : Poly) :=
  ∃ A B : Bag, Layer j A ∧ Layer j B ∧ incidence A=incidence B ∧ p=FD.delta A B D
def Line (j : ℕ) (p : Poly) := ∃ n : ℕ, 0<n ∧ ExactLine j (n • p)

variable {j : ℕ} {p q : Poly}

lemma layer_plus {A B : Bag} (u : Layer j A) (v : Layer j B) : Layer j (A+B) :=
  fun a ha => (Multiset.mem_add.mp ha).elim (u a) (v a)

lemma ExactLine.zero (j : ℕ) : ExactLine j 0 :=
  ⟨0,0,by simp [Layer],by simp [Layer],rfl,by rw [FD.delta,sub_self]⟩

lemma ExactLine.add (a : ExactLine j p) (b : ExactLine j q) : ExactLine j (p+q) := by
  obtain ⟨A,B,u,v,g,rfl⟩ := a
  obtain ⟨U,V,x,y,f,rfl⟩ := b
  refine ⟨A+U,B+V,layer_plus u x,layer_plus v y,by rw [incidence_add,incidence_add,g,f],?_⟩
  rw [FD.delta,FD.delta,FD.delta,FD.total_add,FD.total_add,sub_add_sub_comm]

lemma ExactLine.neg (a : ExactLine j p) : ExactLine j (-p) := by
  obtain ⟨A,B,u,v,g,rfl⟩ := a
  exact ⟨B,A,v,u,g.symm,by rw [FD.delta,FD.delta,neg_sub]⟩

lemma ExactLine.multiple (a : ExactLine j p) (n : ℕ) : ExactLine j (n • p) := by
  induction n with
  | zero => simpa using ExactLine.zero j
  | succ n ih => rw [succ_nsmul]; exact ih.add a

lemma ExactLine.unique (a : ExactLine j p) (h : 2≤j) (e : p.coeff j=0) : p=0 := by
  obtain ⟨A,B,u,v,g,rfl⟩ := a
  have r := (total_head u).sub (total_head v)
  have z := r.2.symm.trans e
  have t : Balance j K A B := ⟨h,kernel,layer_plus u v,g,sub_eq_zero.mp z⟩
  rw [t.unique,FD.delta,sub_self]

lemma Line.add (a : Line j p) (b : Line j q) : Line j (p+q) := by
  obtain ⟨n,u,f⟩ := a
  obtain ⟨m,v,g⟩ := b
  refine ⟨n*m,Nat.mul_pos u v,?_⟩
  rw [smul_add,mul_smul,mul_smul,smul_comm n m p]
  exact (f.multiple m).add (g.multiple n)

lemma Line.neg (a : Line j p) : Line j (-p) := by
  obtain ⟨n,u,f⟩ := a
  exact ⟨n,u,by rw [smul_neg];exact f.neg⟩

lemma Line.sub (a : Line j p) (b : Line j q) : Line j (p-q) := by
  rw [sub_eq_add_neg];exact a.add b.neg

lemma Line.nat (a : Line j p) (n : ℕ) : Line j ((n:Poly)*p) := by
  obtain ⟨m,u,f⟩ := a
  exact ⟨m,u,by rw [←nsmul_eq_mul,smul_comm];exact f.multiple n⟩

lemma Line.unique (a : Line j p) (h : 2≤j) (e : p.coeff j=0) : p=0 := by
  let _ := Pole.char0
  obtain ⟨n,u,f⟩ := a
  have z := f.unique h (by rw [nsmul_eq_mul,←map_natCast (C : Laurent →+* Poly),coeff_C_mul,e,mul_zero])
  rw [nsmul_eq_mul] at z
  exact (mul_eq_zero.mp z).resolve_left (Nat.cast_ne_zero.mpr u.ne')

end D7.Seat
