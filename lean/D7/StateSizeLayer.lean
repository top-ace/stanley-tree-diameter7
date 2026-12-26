import D7.StateSizeJoin

/-!
# First layer at one specified width

The unselected term survives if there are no positive children
and no smaller zero children. A row on the selected side contributes
its loss, the marker plus its loss, or the marker alone.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

def above (p : ℕ) (s : Side) := ∀ c ∈ zeroRows s, p ≤ c.card
def tall (p : ℕ) (s : Side) := positive s = 0 ∧ above p s
def visibleL (p : ℕ) (l w : ℚ) (s : Side) :=
  if tall p s then l^(direct s).card*w^(zeroRows s).card else 0

def piece (p : ℕ) (l w : ℚ) (c : Row) :=
  if c.card<p then cutLoss l c else if c.card=p then w+cutLoss l c else w

def brightLoss (l : ℚ) (s : Side) :=
  residue l (direct s) * ((unpadded s).map (cutLoss l)).prod
def visibleR (p : ℕ) (l w : ℚ) (s : Side) :=
  brightLoss l s * ((zeroRows s).map (piece p l w)).prod

variable (p : ℕ) (l w : ℚ) {s t u v : Side}

lemma left_zero (c : Row) : eval 0 (markLeft p l w c) = if p ≤ c.card then w else 0 := by
  rw [markLeft,eval_add,eval_mul,eval_mul,eval_mul,eval_mul,
    eval_X,zero_mul,zero_mul,mul_zero,zero_add,eval_X_pow,mark_star_at]
  split
  next h => rw [Nat.sub_eq_zero_of_le h,pow_zero,one_mul]
  next h => rw [zero_pow (by omega),zero_mul]

lemma right_zero (hp : 0<p) (c : Row) :
    eval 0 (markRight p l w c) = piece p l w c := by
  rw [markRight,eval_add,eval_mul,eval_mul,eval_X_pow,eval_X_pow,mark_ord_at _ _ _ hp,mark_star_at]
  rcases lt_trichotomy c.card p with e|e|e
  · simp [piece,e,Nat.sub_eq_zero_of_le e.le,(Nat.sub_pos_of_lt e).ne']
  · simp [piece,e,add_comm]
  simp [piece,e.not_gt,e.ne',Nat.sub_eq_zero_of_le e.le,(Nat.sub_pos_of_lt e).ne']

lemma mark_side_low (hp : 0<p) (s : Side) :
    eval 0 (markSideL p l w s) = visibleL p l w s := by
  rw [markSideL,eval_mul,eval_mul,eval_mul,eval_pow,eval_pow,eval_multiset_prod,
    eval_multiset_prod,Multiset.map_map,Multiset.map_map]
  have e : eval 0 (selector p l w) = l := by simp [selector,hp.ne']
  rw [e,eval_add,eval_one,eval_X,add_zero,one_pow,mul_one]
  by_cases a : positive s=0
  · rw [a,Multiset.map_zero,Multiset.prod_zero,mul_one]
    by_cases b : above p s
    · have k : (zeroRows s).map (eval 0 ∘ markLeft p l w) =
          (zeroRows s).map (fun _ => w) :=
        Multiset.map_congr rfl fun c hc => (left_zero p l w c).trans (ite_eq_left (b c hc))
      rw [k,Multiset.map_const',Multiset.prod_replicate,visibleL,ite_eq_left (show tall p s from ⟨a,b⟩)]
    have x : ¬ tall p s := fun h => b h.2
    unfold above at b
    push Not at b
    obtain ⟨c,hc,hn⟩ := b
    have g : 0 ∈ (zeroRows s).map (eval 0 ∘ markLeft p l w) :=
      Multiset.mem_map.mpr ⟨c,hc,(left_zero p l w _).trans (ite_eq_right hn.not_ge)⟩
    rw [Multiset.prod_eq_zero g,mul_zero,visibleL,ite_eq_right x]
  have x : ¬ tall p s := fun h => a h.1
  obtain ⟨j,hj⟩ := Multiset.exists_mem_of_ne_zero a
  have g : 0 ∈ (positive s).map (eval 0 ∘ markLit p l w) :=
    Multiset.mem_map.mpr ⟨j,hj,by simp [markLit]⟩
  rw [Multiset.prod_eq_zero g,mul_zero,zero_mul,visibleL,ite_eq_right x]

lemma mark_side_high (hp : 0<p) (s : Side) :
    eval 0 (markSideR p l w s) = visibleR p l w s := by
  simp [markSideR,visibleR,brightLoss,unpadded,lens_at,eval_multiset_prod,Multiset.map_map,
    mark_ord_at p l w hp,right_zero p l w hp]

lemma mark_sum_zero (hp : 0<p) (s : Side) :
    eval 0 (markSum p l w s) = visibleL p l w s-visibleR p l w s := by
  rw [markSum,eval_add,eval_mul,mark_side_high _ _ _ hp,mark_side_low _ _ _ hp]
  simp [markV,sub_eq_add_neg]

lemma both_tall : tall p s ∧ tall p t ↔ positive s+positive t=0 ∧
    ∀ q ∈ widths s+widths t, p≤q := by
  have e (a : Side) : above p a ↔ ∀ q ∈ widths a, p≤q := by simp [above,widths]
  have g : positive s+positive t=0 ↔ positive s=0 ∧ positive t=0 := by simp
  simp only [tall,e,g,Multiset.mem_add]
  constructor
  · rintro ⟨⟨x,u⟩,y,v⟩
    exact ⟨⟨x,y⟩,fun i hi => hi.elim (u i) (v i)⟩
  rintro ⟨⟨x,y⟩,q⟩
  exact ⟨⟨x,fun i hi => q i (.inl hi)⟩,y,fun i hi => q i (.inr hi)⟩

lemma Singular.L_total (m : Singular s t u v) :
    visibleL p l w s*visibleL p l w t=visibleL p l w u*visibleL p l w v := by
  have e : tall p s ∧ tall p t ↔ tall p u ∧ tall p v := by
    rw [both_tall,both_tall,packet_weights m.compare m.lit,(bare_parts m.es).2,
      (bare_parts m.eu).2,zero_add,zero_add]
    exact and_congr ⟨m.quiet,m.inverse.quiet⟩ Iff.rfl
  have d := congrArg Multiset.card (packet_weights m.compare m.lit)
  rw [Multiset.card_add,Multiset.card_add,zero_widths,zero_widths,zero_widths,zero_widths] at d
  have g (a b : Side) :
      visibleL p l w a*visibleL p l w b =
        if tall p a ∧ tall p b then l^((direct a).card+(direct b).card)*
          w^((zeroRows a).card+(zeroRows b).card) else 0 := by
    by_cases i : tall p a <;> by_cases j : tall p b <;>
      simp [visibleL,i,j,pow_add]
    ring
  rw [g,g,d,(bare_parts m.es).1,(bare_parts m.eu).1,m.direct_size]
  simp only [e]

theorem Singular.width_value (m : Singular s t u v) (hp : 0<p) (hl : 0<l) :
    (visibleR p l w s-visibleL p l w s)*(visibleR p l w t-visibleL p l w t) =
    (visibleR p l w u-visibleL p l w u)*(visibleR p l w v-visibleL p l w v) := by
  have e := congrArg (fun f => eval 0 (markV l*f)) (filter_eq p l w m.compare m.lit hp hl)
  simp only [mark_behind,eval_sub,eval_mul,mark_sum_zero _ _ _ hp,
    mark_side_low _ _ _ hp] at e
  rw [m.L_total] at e
  linear_combination e

end D7.State
