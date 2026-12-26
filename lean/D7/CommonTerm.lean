import D7.Initial

/-!
# The first coefficient survives marked numerator corrections

Each changed block contributes a positive power at its new index.
Differentiating the collected input, and multiplying back lower-index
factors, cannot affect that index or any higher index. There is no
bound on the set of possible shifts in the coefficient comparison.
-/

noncomputable section
open scoped Classical
open OrderDual
namespace D7.Initial

variable {j : ℕ} (a : Input j)

def InitialTerm (s : Series) (m : Mon) (c : ℚ) : Prop :=
  s m = c ∧ c ≠ 0 ∧ ∀ u, toLex u < toLex m → s u = 0

def candidates :=
  (a.terms ×ˢ Finset.range (j+2)).image (fun pr => bump pr.1 pr.2)

lemma support {m : Mon} (h : base a m ≠ 0) : m ∈ candidates a := by
  obtain ⟨p,hp,nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨r,hr,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
  have e : bump p r = m := by
    by_contra hn
    exact ne (ite_eq_right hn)
  exact Finset.mem_image.mpr ⟨(p,r),Finset.mem_product.mpr ⟨hp,hr⟩,e⟩

theorem base_initial :
    ∃ m c, InitialTerm (base a) m c ∧ ∀ p ∈ a.terms, toLex m < toLex (barrier j p) := by
  obtain ⟨p,hp⟩ := choose_term a
  let w := bump p (j+1)
  have hw : base a w ≠ 0 := by
    rw [show w=bump p (j+1) from rfl,witness a hp]
    exact mul_ne_zero (a.present p hp.1) (highest_ne j)
  let S := (candidates a).filter (fun u => base a u ≠ 0)
  have mem : w ∈ S := Finset.mem_filter.mpr ⟨support a hw,hw⟩
  obtain ⟨m,hm,hmin⟩ := S.exists_min_image toLex ⟨w,mem⟩
  refine ⟨m,base a m,⟨rfl,(Finset.mem_filter.mp hm).2,?_⟩,?_⟩
  · intro u hu
    by_contra ne
    exact (not_lt_of_ge (hmin u (Finset.mem_filter.mpr ⟨support a ne,ne⟩))) hu
  · intro v hv
    exact lt_of_le_of_lt (hmin w mem) (lt_of_lt_of_le (before_barrier a hp.1) (hp.2.1 v hv))

/-- Index support of one term of a marked-block correction.
Here cut represents the derivative multi-index and low the factors
restored at the former ordinary indices or at the root. -/
def Produced (p : Entry) (m : Mon) : Prop :=
  ∃ (N : ℕ) (cut low high : Mon),
    p.1 < N ∧ m = p.2 - cut + low + high ∧
    (∀ i, N ≤ i → expAt cut i = 0 ∧ expAt low i = 0) ∧
    (∀ i, N < i → expAt high i = 0) ∧ 0 < expAt high N

lemma produced_later (j : ℕ) {p : Entry} {m : Mon} (h : Produced p m) :
    toLex (barrier j p) < toLex m := by
  obtain ⟨N,u,v,w,hn,rfl,low,high,pos⟩ := h
  have compare (i : ℕ) (hi : N ≤ i) :
      expAt (barrier j p) i = expAt p.2 i ∧
      expAt (p.2-u+v+w) i = expAt p.2 i + expAt w i := by
    have lt := lt_of_lt_of_le hn hi
    obtain ⟨hu,hv⟩ := low _ hi
    constructor
    · simp [barrier_exp,lt,lt.ne]
    · unfold expAt at *
      rw [Finsupp.add_apply,Finsupp.add_apply,Finsupp.tsub_apply,hu,hv,Nat.sub_zero,add_zero]
  apply lex_lt N
  · intro i hi
    obtain ⟨ha,hb⟩ := compare _ hi.le
    rw [ha,hb,high i hi,add_zero]
  · obtain ⟨ha,hb⟩ := compare N le_rfl
    rw [ha,hb]
    exact Nat.lt_add_of_pos_right pos

/-- A nonempty list of chosen blocks gives precisely the support conditions
needed above. Several blocks can attain the same largest index. -/
lemma marked_blocks {B : Type} [Fintype B] [Nonempty B] (p : Entry)
    (index power : B → ℕ) (cut low : Mon)
    (large : ∀ b, p.1 < index b) (pos : ∀ b, 0 < power b)
    (supp : ∀ i, (∀ b, index b ≤ i) → expAt cut i = 0 ∧ expAt low i = 0) :
    Produced p (p.2-cut+low+∑ b, Finsupp.single (toDual (index b)) (power b)) := by
  obtain ⟨r,hr,gt⟩ := Finset.univ.exists_max_image index Finset.univ_nonempty
  let high : Mon := ∑ b, Finsupp.single (toDual (index b)) (power b)
  refine ⟨index r,cut,low,high,large r,rfl,?_,?_,?_⟩
  · exact fun i hi => supp i (fun b => le_trans (gt b (Finset.mem_univ _)) hi)
  · intro i hi
    unfold expAt high
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero (fun b hb => ?_)
    exact Finsupp.single_eq_of_ne (show toDual i ≠ toDual (index b) from
      fun e => (lt_of_le_of_lt (gt b hb) hi).ne' (congrArg ofDual e))
  · unfold expAt high
    rw [Finsupp.finsetSum_apply]
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨r,hr,by rw [Finsupp.single_eq_same]; exact pos r⟩

/-- A support hypothesis is sufficient even for an infinite family of
coefficient functions. It is imposed on the differences after collecting
ordinary-label coefficients at each root. -/
theorem common_initial {D : Type} (R : D → Series)
    (h : ∀ d m, R d m ≠ base a m → ∃ p ∈ a.terms, Produced p m) :
    ∃ m c, InitialTerm (base a) m c ∧ ∀ d, InitialTerm (R d) m c := by
  obtain ⟨m,c,orig,early⟩ := base_initial a
  have same (d : D) (u : Mon) (le : toLex u ≤ toLex m) : R d u = base a u := by
    by_contra ne
    obtain ⟨p,hp,prod⟩ := h d u ne
    exact (not_lt_of_ge le) ((early p hp).trans (produced_later j prod))
  exact ⟨m,c,orig,fun d => ⟨(same d m le_rfl).trans orig.1,orig.2.1,
    fun u hu => (same d u hu.le).trans (orig.2.2 u hu)⟩⟩

end D7.Initial
