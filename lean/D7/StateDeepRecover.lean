import D7.StateDeepMarker

/-!
# Recovering all smaller widths on a quiet opposite side

Induct in increasing width. For a nonminimal width, a smaller row
kills the unmatched first coefficient. For the minimum use the
next-to-leading marker coefficient instead.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open RowRec (group)

variable {s t u v : Side} {l : ℚ} {p : ℕ} {A B : Multiset Row}

lemma Reads.equal_pos {f g : ℚ → ℚ} {a b : Multiset ℚ} (h : Reads f a) (k : Reads g b)
    (e : ∀ w, 0<w → f w=g w) : a=b := by
  apply h.equal k
  obtain ⟨x,U,_,_,hi⟩ := h
  obtain ⟨y,V,_,_,hj⟩ := k
  have q : C x * RowRec.product U = C y * RowRec.product V := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro w hw
    change eval w _ = eval w _
    rw [eval_mul,eval_mul,eval_C,eval_C,←hi,←hj,e w hw]
  intro w
  have u := congrArg (eval w) q
  rw [eval_mul,eval_mul,eval_C,eval_C] at u
  exact (hi w).trans (u.trans (hj w).symm)

lemma no_width_zero (s t : Side) : group (zeroRows s+zeroRows t) 0=0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro c h
  obtain ⟨hc,g⟩ := Multiset.mem_filter.mp h
  exact (valid_joint _ _ _ hc).1.ne g

lemma above_all {s t : Side} (h : ∀ c ∈ zeroRows s+zeroRows t, p≤c.card) :
    above p s ∧ above p t :=
  ⟨fun _ e => h _ (Multiset.mem_add.mpr (.inl e)),fun _ e => h _ (Multiset.mem_add.mpr (.inr e))⟩

lemma all_large (e : A.map Multiset.card=B.map Multiset.card)
    (h : ∀ c ∈ A, p≤c.card) : ∀ c ∈ B, p≤c.card := by
  intro c hc
  have k : c.card ∈ A.map Multiset.card := by rw [e];exact Multiset.mem_map.mpr ⟨_,hc,rfl⟩
  obtain ⟨d,hd,n⟩ := Multiset.mem_map.mp k
  rw [←n]
  exact h d hd

lemma Singular.deep_step (m : Singular s t u v) (h : positive t=0)
    (d : direct t=direct v) (g : Trunk.leaves s=Trunk.leaves u)
    (hp : 0<p) (a : State.above (p+2) s) (b : State.above (p+2) u)
    (k : Multiset.Rel (pairedAt p) (zeroRows s+zeroRows t) (zeroRows u+zeroRows v)) :
    group (zeroRows s+zeroRows t) p=group (zeroRows u+zeroRows v) p := by
  obtain ⟨l,hs,ht,hu,hv,sep⟩ := sampling s t u v
  apply sample_rows sep
  have left (c : Row) (hc : c ∈ zeroRows s+zeroRows t) :=
    (Multiset.mem_add.mp hc).elim hs.loss ht.loss
  have right (c : Row) (hc : c ∈ zeroRows u+zeroRows v) :=
    (Multiset.mem_add.mp hc).elim hu.loss hv.loss
  apply (reads_pieces p left).equal_pos (reads_pieces p right)
  intro w hw
  have e := m.deep_value h d g hp a b k hs.1 hw.ne'
  obtain ⟨nz,lt⟩ := deep_multiplier hs ht m.lit.1
  have z : (sumLoss p l (zeroRows s+zeroRows t)-sumLoss p l (zeroRows u+zeroRows v))*
      eval 0 (allLeft p l w (zeroRows s+zeroRows t)) = 0 := by
    by_cases f : ∀ c ∈ zeroRows s+zeroRows t, p≤c.card
    · have n : (zeroRows s+zeroRows t).card=(zeroRows u+zeroRows v).card := by
        simpa only [Multiset.card_map] using congrArg Multiset.card m.zero_profile
      have pos : 0<(zeroRows s+zeroRows t).card := by
        rw [Multiset.card_add]
        exact Nat.add_pos_left (Multiset.card_pos.mpr m.ds) _
      have q := marker_equal lt pos f (all_large m.zero_profile f) n
        (fun _ h0 => m.deep_value h d g hp a b k hs.1 h0)
      rw [q,sub_self,zero_mul]
    rw [mark_low_some f,mul_zero]
  rw [mul_assoc (l^_),z,mul_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left nz.ne')).resolve_left hw.ne')

theorem Singular.deep_recover (m : Singular s t u v) (h : positive t=0)
    (d : direct t=direct v) (g : Trunk.leaves s=Trunk.leaves u)
    (p : ℕ) (hp : 0<p) (a : State.above (p+2) s) (b : State.above (p+2) u) :
    group (zeroRows s+zeroRows t) p=group (zeroRows u+zeroRows v) p := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    apply m.deep_step h d g hp a b
    apply pair_sizes m.zero_profile
    intro q hq
    by_cases k : q=0
    · rw [k,no_width_zero,no_width_zero]
    exact ih q hq (Nat.pos_of_ne_zero k)
      (fun c hc => (Nat.add_le_add_right hq.le 2).trans (a c hc))
      (fun c hc => (Nat.add_le_add_right hq.le 2).trans (b c hc))

end D7.State
