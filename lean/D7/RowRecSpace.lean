import D7.RowRecResidual

/-!
# The space of projected comparisons

Each rational direction yields a pair of arrays. Their span is taken
before any support or degree count. In particular a zero numerator in
one projection never removes the corresponding size from the budget.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

abbrev Vector := ℕ → ℚ
abbrev Directions := Vector → Vector

def moving (L : Multiset ℕ) (F : Directions) :=
  L.toFinset.filter fun p => ∃ z, F z p ≠ 0

def projections (F G : Directions) : Submodule ℚ (Vector × Vector) :=
  Submodule.span ℚ (Set.range fun z => (F z,G z))

def rho (F G : Directions) := Module.finrank ℚ (projections F G)

structure Family (L M : Multiset ℕ) (h : ℕ) (F G : Directions) : Prop where
  sizes : Sizes L M h
  valid : ∀ z, Relation L M h (F z) (G z)
  nonzero : ∃ z p, F z p≠0 ∨ G z p≠0

variable {L M : Multiset ℕ} {h : ℕ} {F G : Directions}

lemma moving_mem {p : ℕ} : p∈moving L F ↔ p∈L ∧ ∃ z, F z p≠0 := by
  simp [moving]

lemma moving_sub (L : Multiset ℕ) (F : Directions) : moving L F ⊆ L.toFinset :=
  Finset.filter_subset _ _

lemma moving_cost {p : ℕ} (hg : ∀ z, supported M h (G z)) (hp : p ∈ moving M G) :
    h≤M.count p := by
  obtain ⟨_,z,ne⟩ := moving_mem.mp hp
  exact le_of_not_gt (fun lt => ne (hg z _ lt))

lemma column_smul (L : Multiset ℕ) (h : ℕ) (a : ℚ) (f : Vector) :
    column L h (a • f) = C a * column L h f := column_scalar L h f a

lemma relation_zero (L M : Multiset ℕ) (h : ℕ) : Relation L M h 0 0 :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,by simp [Cross,column]⟩

lemma relation_add {f g f' g' : Vector} (a : Relation L M h f g) (b : Relation L M h f' g') :
    Relation L M h (f+f') (g+g') := by
  refine ⟨fun p hp => by rw [Pi.add_apply,a.left p hp,b.left p hp,zero_add],
    fun p hp => by rw [Pi.add_apply,a.right p hp,b.right p hp,zero_add],?_⟩
  rw [Cross,column_add,column_add,divX_add,divX_add]
  have h₁ := a.cross
  have h₂ := b.cross
  unfold Cross at h₁ h₂
  linear_combination h₁+h₂

lemma relation_smul {f g : Vector} (r : Relation L M h f g) (a : ℚ) :
    Relation L M h (a • f) (a • g) := by
  refine ⟨fun p hp => by rw [Pi.smul_apply,r.left p hp,smul_zero],
    fun p hp => by rw [Pi.smul_apply,r.right p hp,smul_zero],?_⟩
  rw [Cross,column_smul,column_smul,divX_C_mul,divX_C_mul]
  have he := r.cross
  unfold Cross at he
  linear_combination C a*he

lemma Family.projected (e : Family L M h F G) (w : projections F G) :
    Relation L M h w.val.1 w.val.2 := by
  apply Submodule.span_induction (R:=ℚ) (p:=fun v _ => Relation L M h v.1 v.2)
    _ _ _ _ w.property
  · rintro _ ⟨z,rfl⟩
    exact e.valid z
  · exact relation_zero L M h
  · exact fun _ _ _ _ a b => relation_add a b
  · exact fun a _ _ r => relation_smul r a

lemma Family.projected_support (e : Family L M h F G) (w : projections F G) (p : ℕ) :
    (p∉moving L F → w.val.1 p=0) ∧
    (p∉moving M G → w.val.2 p=0) ∧
    (p∉moving (L+M) (F+G) → (w.val.1+w.val.2) p=0) := by
  apply Submodule.span_induction (R:=ℚ)
    (p:=fun v _ => (p∉moving L F → v.1 p=0) ∧ (p∉moving M G → v.2 p=0) ∧
      (p∉moving (L+M) (F+G) → (v.1+v.2) p=0)) _ _ _ _ w.property
  · rintro _ ⟨z,rfl⟩
    have zero {K : Multiset ℕ} {H : Directions} (r : supported K h (H z))
        (hn : p∉moving K H) : H z p=0 := by
      by_contra ne
      have hp : h≤K.count p := le_of_not_gt fun h => ne (r p h)
      exact hn (moving_mem.mpr ⟨Multiset.count_pos.mp (e.sizes.pos.trans_le hp),z,ne⟩)
    exact ⟨zero (e.valid z).left,zero (e.valid z).right,zero (H:=F+G) (e.valid z).support⟩
  · simp
  · rintro x y _ _ ⟨x₁,x₂,x₃⟩ ⟨y₁,y₂,y₃⟩
    refine ⟨fun h => by simp [x₁ h,y₁ h],fun h => by simp [x₂ h,y₂ h],?_⟩
    intro hn
    have a := x₃ hn
    have b := y₃ hn
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply] at a b ⊢
    linear_combination a+b
  · rintro a x _ ⟨x₁,x₂,x₃⟩
    refine ⟨fun h => by simp [x₁ h],fun h => by simp [x₂ h],?_⟩
    intro hn
    rw [Prod.smul_fst,Prod.smul_snd,←smul_add,Pi.smul_apply,x₃ hn,smul_zero]

def differences (A U : Side) (h : ℕ) : Directions := fun z => entries z A U h

theorem DifferentData.family {A B U V : Side} (e : DifferentData A B U V)
    (o : ChangeOrder A B U V h) :
    Family (profile A) (profile B) h (differences A U h) (differences B V h) := by
  refine ⟨e.sizes o,e.relation o,?_⟩
  obtain ⟨z,p,hp⟩ := o.seen
  exact ⟨z,p,hp.imp (mul_ne_zero (scalar_ne (e.sizes o).pos)) (mul_ne_zero (scalar_ne (e.sizes o).pos))⟩

end D7.RowRec
