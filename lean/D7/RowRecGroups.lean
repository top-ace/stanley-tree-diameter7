import D7.RowRecJet

/-!
# Grouped moments at a regular test point

The size multiset contains one copy for every row. Only the denominator
of each individual summand is required to be nonzero when evaluating.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def profile (A : Side) : Multiset ℕ := A.map Multiset.card

def group (A : Side) (p : ℕ) : Side := A.filter (fun c => p=c.card)

def values (z : ℕ → ℚ) (A : Side) (p : ℕ) := (group A p).map (form z)

def change (z : ℕ → ℚ) (A B : Side) (k p : ℕ) :=
  moment (values z A p) k - moment (values z B p) k

def earlier (z : ℕ → ℚ) (A B : Side) (k : ℕ) : Prop :=
  ∀ j, 0<j → j<k → ∀ p, change z A B j p=0

def scaled (z : ℕ → ℚ) (A : Side) (v : ℚ) : Multiset ℚ :=
  A.map fun c => form z c / (v+c.card)

def base (L : Multiset ℕ) : Poly := product (L.map Nat.cast)

def regular (L : Multiset ℕ) (v : ℚ) : Prop := ∀ p ∈ L, v+(p:ℚ)≠0

lemma regular_ext (L : Multiset ℕ) {P Q : Poly}
    (eq : ∀ v, regular L v → eval v P = eval v Q) : P=Q := by
  apply eq_of_infinite_eval_eq
  apply ((L.toFinset.finite_toSet.image (fun p : ℕ => -(p:ℚ))).infinite_compl).mono
  intro v hv
  apply eq
  intro p hp he
  exact hv ⟨p,Multiset.mem_toFinset.mpr hp,(eq_neg_of_add_eq_zero_left he).symm⟩

lemma profile_cons (c : Row) (A : Side) :
    profile (c ::ₘ A) = c.card ::ₘ profile A := by simp [profile]

lemma group_card (A : Side) (p : ℕ) : (group A p).card = (profile A).count p :=
  (Multiset.count_map _ _ _).symm

lemma values_card (z : ℕ → ℚ) (A : Side) (p : ℕ) :
    (values z A p).card = (profile A).count p := by
  rw [values,Multiset.card_map,group_card]

lemma short_change {z : ℕ → ℚ} {A B : Side} {k p : ℕ}
    (same : profile A=profile B) (low : earlier z A B k)
    (lt : (profile A).count p < k) : change z A B k p = 0 := by
  have eq : values z A p = values z B p := by
    apply moments_determine
    · rw [values_card,values_card,same]
    · intro j hj hle
      rw [values_card] at hle
      exact sub_eq_zero.mp (low j hj (hle.trans_lt lt) p)
  rw [change,eq,sub_self]

lemma form_direction (z : ℕ → ℚ) (c : Row) :
    form (direction z) c = C (c.card:ℚ)+C (form z c)*X := by
  induction c using Multiset.induction_on with
  | empty => simp [form]
  | cons i c ih =>
    rw [form,Multiset.map_cons,Multiset.sum_cons,←form,ih,Multiset.card_cons,
      show form z (i ::ₘ c) = z i + form z c by simp [form]]
    simp [direction,displacement]
    ring

lemma base_cons (p : ℕ) (L : Multiset ℕ) : base (p ::ₘ L) = (X+C (p:ℚ))*base L := by
  rw [base,Multiset.map_cons,product_cons]; rfl

lemma scaled_cons (z : ℕ → ℚ) (A : Side) (c : Row) (v : ℚ) :
    scaled z (c ::ₘ A) v = (form z c / (v+c.card)) ::ₘ scaled z A v := by
  simp [scaled]

lemma eval_direction (z : ℕ → ℚ) (A : Side) (v : ℚ) (hv : regular (profile A) v) :
    eval (C v) (full (direction z) A) =
      C (eval v (base (profile A))) * elementary (scaled z A v) := by
  induction A using Multiset.induction_on with
  | empty => simp [full,product,base,profile,scaled,elementary]
  | cons c A ih =>
    rw [profile_cons] at hv
    have hn := hv c.card (Multiset.mem_cons.mpr (Or.inl rfl))
    have factor : C v + form (direction z) c =
        C (v+c.card)*(1+C (form z c/(v+c.card))*X) := by
      rw [form_direction,mul_add,mul_one,←mul_assoc,←map_mul,mul_div_cancel₀ _ hn,map_add]
      ring
    rw [full,Multiset.map_cons,product_cons,←full,eval_mul,eval_add,eval_X,eval_C,
      factor,ih (fun p hp => hv p (Multiset.mem_cons.mpr (Or.inr hp))),
      profile_cons,base_cons,eval_mul,eval_add,eval_X,
      eval_C,map_mul,scaled_cons,elementary_cons]
    ring

lemma eval_jet (z : ℕ → ℚ) (A : Side) (v : ℚ) (hv : regular (profile A) v) (k : ℕ) :
    eval v (jet k (full (direction z) A)) =
      eval v (base (profile A)) * (elementary (scaled z A v)).coeff k := by
  rw [jet_eval,eval_direction z A v hv,coeff_C_mul]

lemma moment_group_cons (z : ℕ → ℚ) (A : Side) (c : Row) (p k : ℕ) :
    moment (values z (c ::ₘ A) p) k =
      (if p=c.card then (form z c)^k else 0) + moment (values z A p) k := by
  by_cases he : p=c.card
  · rw [ite_eq_left he,values,group,Multiset.filter_cons_of_pos (p:=fun c : Row => p=c.card) (a:=c) _ he,Multiset.map_cons,
      moment_cons]
    rfl
  · rw [ite_eq_right he,zero_add,values,group,Multiset.filter_cons_of_neg (p:=fun c : Row => p=c.card) (a:=c) _ he]
    rfl

lemma scaled_moment (z : ℕ → ℚ) (A : Side) (v : ℚ) (k : ℕ) (S : Finset ℕ)
    (hs : ∀ p ∈ profile A, p ∈ S) :
    moment (scaled z A v) k =
      ∑ p ∈ S, moment (values z A p) k / (v+p)^k := by
  induction A using Multiset.induction_on with
  | empty => simp [scaled,moment,values,group]
  | cons c A ih =>
    rw [profile_cons] at hs
    have hc := hs c.card (Multiset.mem_cons.mpr (Or.inl rfl))
    rw [scaled,Multiset.map_cons,←scaled,moment_cons,div_pow,
      ih (fun p hp => hs p (Multiset.mem_cons.mpr (Or.inr hp)))]
    simp only [moment_group_cons,add_div,Finset.sum_add_distrib,ite_div,zero_div]
    rw [Finset.sum_ite_eq',ite_eq_left hc]

def fractions (L : Multiset ℕ) (k : ℕ) (f : ℕ → ℚ) (v : ℚ) :=
  ∑ p ∈ L.toFinset, f p / (v+p)^k

lemma scaled_change {A B : Side} (same : profile A=profile B)
    (z : ℕ → ℚ) (k : ℕ) (v : ℚ) :
    moment (scaled z A v) k - moment (scaled z B v) k =
      fractions (profile A) k (change z A B k) v := by
  rw [scaled_moment z A v k (profile A).toFinset (fun _ => Multiset.mem_toFinset.mpr),
    scaled_moment z B v k (profile A).toFinset
      (fun _ h => Multiset.mem_toFinset.mpr (same.symm ▸ h)),←Finset.sum_sub_distrib]
  simp only [fractions,change,sub_div]

lemma scaled_earlier {A B : Side} {z : ℕ → ℚ} {k : ℕ}
    (same : profile A=profile B) (low : earlier z A B k) (v : ℚ) :
    ∀ j, 0<j → j<k → moment (scaled z A v) j = moment (scaled z B v) j := by
  intro j hj lt
  rw [←sub_eq_zero,scaled_change same, fractions]
  exact Finset.sum_eq_zero (fun p _ => by rw [low j hj lt p,zero_div])

theorem jet_earlier {A B : Side} {z : ℕ → ℚ} {k : ℕ}
    (same : profile A=profile B) (low : earlier z A B k) :
    ∀ i, i<k → jet i (delta z A B) = 0 := by
  intro i hi
  apply regular_ext (profile A)
  intro v hv
  have hv' : regular (profile B) v := same ▸ hv
  rw [delta,jet_sub,eval_sub,eval_jet z A v hv,eval_jet z B v hv',
    newton_low (scaled_earlier same low v) i hi,same,sub_self,eval_zero]

theorem first_column_at {A B : Side} {z : ℕ → ℚ} {k : ℕ}
    (same : profile A=profile B) (hk : 0<k) (low : earlier z A B k)
    (v : ℚ) (hv : regular (profile A) v) :
    (k:ℚ) * eval v (jet k (delta z A B)) =
      (-1:ℚ)^(k-1)*eval v (base (profile A))*fractions (profile A) k (change z A B k) v := by
  have hv' : regular (profile B) v := same ▸ hv
  rw [delta,jet_sub,eval_sub,eval_jet z A v hv,eval_jet z B v hv',←same,←scaled_change same]
  linear_combination eval v (base (profile A)) * newton_first hk (scaled_earlier same low v)

end D7.RowRec
