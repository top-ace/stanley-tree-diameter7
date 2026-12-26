import D7.StateOpposite

/-!
# Initial coefficients along the positive-child curve

All expansions are exact divisibility statements in K[T]. In particular
the initial coefficient is allowed to vanish. Only terms of orders
zero, two and three occur in the intermediate terminal expressions.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

variable {K : Type} [Field K]

def Starts (n : ℕ) (a : K) (f : K[X]) : Prop := ∃ q, f = X^n * q ∧ eval 0 q = a

def Slot (f : K[X]) (a b c : K) : Prop :=
  ∃ q, f = C a + X^2*C b + X^3*q ∧ eval 0 q = c

variable {a b c u v w : K} {f g : K[X]} {m n : ℕ}

lemma starts_zero (h : eval 0 f = a) : Starts 0 a f := ⟨f,by simp,h⟩

lemma Starts.add (h : Starts n a f) (k : Starts n b g) : Starts n (a+b) (f+g) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := k
  exact ⟨p+q,(mul_add _ _ _).symm,eval_add⟩

lemma Starts.mul (h : Starts n a f) (k : Starts m b g) : Starts (n+m) (a*b) (f*g) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := k
  exact ⟨p*q,by rw [pow_add]; ring,eval_mul⟩

lemma Starts.scale (h : Starts n a f) (k : eval 0 g = b) : Starts n (b*a) (g*f) := by
  simpa only [zero_add] using (starts_zero k).mul h

lemma Starts.eq (h : Starts n a f) (k : Starts n b f) : a=b := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,e,rfl⟩ := k
  exact congrArg (eval 0) (mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) e)

lemma Starts.of_eq (h : Starts n a f) (k : Starts n b g) (e : f=g) : a=b :=
  h.eq (e.symm ▸ k)

lemma starts_prod {ι : Type} (s : Multiset ι)
    (n : ι → ℕ) (a : ι → K) (f : ι → K[X]) (h : ∀ i ∈ s, Starts (n i) (a i) (f i)) :
    Starts (s.map n).sum (s.map a).prod (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero,Multiset.sum_zero,Multiset.prod_zero]
             exact starts_zero eval_one
  | cons i s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons]
    exact (h i (Multiset.mem_cons_self _ _)).mul
      (ih fun j hj => h j (Multiset.mem_cons_of_mem hj))

lemma Slot.eval (h : Slot f a b c) : Polynomial.eval 0 f = a := by
  obtain ⟨q,rfl,_⟩ := h
  simp

lemma Slot.add (h : Slot f a b c) (k : Slot g u v w) :
    Slot (f+g) (a+u) (b+v) (c+w) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := k
  exact ⟨p+q,by rw [map_add,map_add]; ring,eval_add⟩

lemma Slot.mul (h : Slot f a b c) (k : Slot g u v w) :
    Slot (f*g) (a*u) (a*v+b*u) (a*w+c*u) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := k
  refine ⟨C a*q + p*C u + X*(C b+X*p)*(C v+X*q),?_,?_⟩
  · simp only [map_mul,map_add]
    ring
  simp

lemma Slot.cube (h : Slot f 0 0 c) : Starts 3 c f := by
  obtain ⟨p,rfl,k⟩ := h
  exact ⟨p,by simp,k⟩

lemma Slot.vanish (h : Slot f 0 b c) : Starts 1 0 f := by
  obtain ⟨p,rfl,_⟩ := h
  exact ⟨X*C b+X^2*p,by simp; ring,by simp⟩

lemma slot_const (a : K) : Slot (C a) a 0 0 := ⟨0,by simp,eval_zero⟩

lemma slot_one : Slot (1 : K[X]) 1 0 0 := by simpa using slot_const (1:K)

lemma slot_z : Slot (1 + (X:K[X])^3) 1 0 1 := ⟨1,by simp,eval_one⟩

lemma slot_z_pow (i : ℕ) : Slot ((1+(X:K[X])^3)^i) 1 0 (i:K) := by
  induction i with
  | zero => simpa using (slot_one (K:=K))
  | succ i ih => simpa [pow_succ,add_comm] using ih.mul slot_z

end D7.State
