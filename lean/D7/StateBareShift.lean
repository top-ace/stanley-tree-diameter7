import D7.StateDiscRead

/-!
# The bare centre on a moving-root curve

Its first nonzero unselected coefficient occurs three orders later.
Each zero child of size one contributes 1 + ℓ/(b−a). No larger
zero child contributes at this order.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

variable {K : Type} [Field K] {f g : K[X]} {n m : ℕ} {a b : K}

lemma Starts.lower (h : Starts m a f) (e : n<m) : Starts n 0 f := by
  obtain ⟨q,rfl,_⟩ := h
  refine ⟨X^(m-n)*q,?_,?_⟩
  · rw [←mul_assoc,←pow_add,Nat.add_sub_of_le e.le]
  rw [eval_mul,eval_X_pow,zero_pow (Nat.sub_pos_of_lt e).ne',zero_mul]

lemma Starts.sub (h : Starts n a f) (k : Starts n b g) : Starts n (a-b) (f-g) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := k
  exact ⟨p-q,(mul_sub _ _ _).symm,eval_sub _ _ _⟩

lemma starts_gap {ι : Type} (l : Multiset ι) (f g : ι → K[X]) (u d : ι → K)
    (hf : ∀ i ∈ l, eval 0 (f i) = u i) (hg : ∀ i ∈ l, eval 0 (g i) = u i)
    (hd : ∀ i ∈ l, Starts 3 (u i*d i) (f i-g i)) :
    Starts 3 ((l.map u).prod*(l.map d).sum) ((l.map f).prod-(l.map g).prod) := by
  induction l using Multiset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | cons i l ih =>
    have hi := Multiset.mem_cons_self i l
    have r := ih (fun j hj => hf j (Multiset.mem_cons_of_mem hj))
      (fun j hj => hg j (Multiset.mem_cons_of_mem hj))
      (fun j hj => hd j (Multiset.mem_cons_of_mem hj))
    have e : eval 0 (l.map g).prod = (l.map u).prod := by
      rw [eval_multiset_prod,Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun j hj =>
        hg j (Multiset.mem_cons_of_mem hj))
    have k := (r.scale (hf _ hi)).add ((hd _ hi).scale e)
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons]
    convert k using 1 <;> ring

variable (r : Arc K)

def Arc.gap (c : Row) : K :=
  if c.card = 1 then 1+(c.sum:K)/(r.b-r.a) else 0

def Arc.zeroCost (s : Side) := ((zeroRows s).map r.shadow).prod
def Arc.offset (s : Side) := r.a - Trunk.leaves s +
  ((singleRows s).card:K) + (singleLabels s:K)/(r.b-r.a)

lemma Arc.dark_gap (h : r.b ≠ r.a) (ha : ∀ i : ℕ, r.a ≠ i)
    {c : Row} (hc : 0<c.card) :
    Starts 3 (r.shadow c*r.gap c)
      (darkTerm r.x arcV r.y arcZ r.g 1 r.x c -
        darkTerm r.x arcV r.y arcZ r.g r.y arcV c) := by
  have eq : darkTerm r.x arcV r.y arcZ r.g 1 r.x c -
      darkTerm r.x arcV r.y arcZ r.g r.y arcV c =
      X^(3*c.card)*((1-r.y)*r.Urow c+(r.x-r.y*arcV)*r.Wrow c) := by
    rw [darkTerm,darkTerm,r.Urow_rule]
    linear_combination (r.x-r.y*arcV)*r.Wrow_rule c
  rw [eq]
  by_cases e : c.card=1
  · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp e
    rw [e,mul_one]
    refine ⟨_,rfl,?_⟩
    have ne := sub_ne_zero.mpr h
    simp only [eval_add,eval_sub,eval_mul,eval_one,(r.Urow_slot ha _).eval,r.x_slot.eval,
      (r.Wrow_slot _).eval,show eval 0 r.y=0 by simp [Arc.y]]
    simp [Arc.shadow,Arc.gap,Arc.A]
    field_simp
    ring
  rw [Arc.gap,ite_eq_right e,mul_zero]
  exact (show Starts (3*c.card) _ _ from ⟨_,rfl,rfl⟩).lower (by omega)

lemma Arc.gap_sum (s : Side) :
    ((zeroRows s).map r.gap).sum =
      ((singleRows s).card:K)+(singleLabels s:K)/(r.b-r.a) := by
  unfold singleLabels singleRows
  generalize zeroRows s = l
  induction l using Multiset.induction_on with
  | empty => simp
  | cons c l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.filter_cons]
    by_cases e : c.card=1 <;> simp [Arc.gap,e]
    ring

lemma Arc.bare_change (h : r.b ≠ r.a) (ha : ∀ i : ℕ, r.a ≠ i)
    {s : Side} (b : effective s=0) :
    Starts 3 (r.zeroCost s*(r.offset s-r.a))
      (leftState r.x arcV r.y arcZ r.g s - rightState r.x arcV r.y arcZ r.g s) := by
  let R := ((zeroRows s).map (darkTerm r.x arcV r.y arcZ r.g r.y arcV)).prod
  have g := starts_gap (zeroRows s) (darkTerm r.x arcV r.y arcZ r.g 1 r.x)
    (darkTerm r.x arcV r.y arcZ r.g r.y arcV) r.shadow r.gap
    (fun _ hi => r.dark_at _ _ (zero_size hi)) (fun _ hi => r.dark_at _ _ (zero_size hi))
    (fun _ hi => r.dark_gap h ha (zero_size hi))
  rw [r.gap_sum] at g
  have i := slot_z_pow (K:=K) (Trunk.leaves s)
  obtain ⟨p,hp,he⟩ := i
  have d : Starts 3 (Trunk.leaves s:K) (arcZ^Trunk.leaves s-1) :=
    ⟨p,by rw [arcZ,hp]; simp,he⟩
  have e : eval 0 R = r.zeroCost s := r.dark_prod _ _ _
  have k := g.sub (d.scale e)
  simp only [leftState,rightState,ordinaryTerm,(bare_parts b).1,(bare_parts b).2,
    terminalProd,Multiset.map_zero,Multiset.prod_zero,one_mul,pow_zero,b]
  unfold Arc.zeroCost Arc.offset
  unfold R Arc.zeroCost at k
  convert k using 1 <;> ring

end D7.State
