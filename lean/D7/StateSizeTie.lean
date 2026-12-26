import D7.StateSizeDelay

/-!
# The tied term on an active side

Two positive children already kill the first coefficient of the
unselected side. With one positive child it can survive, but its
value times the bare marker power depends only on the aggregate
width multiset, the direct row and that one positive child.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open RowRec (group)
open scoped Classical

variable (l w : ℚ) {p : ℕ} {s t u v : Side}

def delayTerm (p : ℕ) (l w : ℚ) (A : Multiset Tag) :=
  ((A.map (markLit p l w)).prod).coeff 1
def indicator (p : ℕ) (w : ℚ) (i : ℕ) := if p ≤ i then w else 0
def delayWeight (p : ℕ) (w : ℚ) (s : Side) := ((widths s).map (indicator p w)).prod

lemma bright_zero (p : ℕ) {A : Multiset Tag} (h : A ≠ 0) :
    eval 0 ((A.map (markLit p l w)).prod) = 0 := by
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨A',rfl⟩ := Multiset.exists_cons_of_mem ha
  simp [markLit]

lemma dark_weight (p : ℕ) (s : Side) :
    eval 0 ((zeroRows s).map (markLeft p l w)).prod = delayWeight p w s := by
  rw [eval_multiset_prod,Multiset.map_map,delayWeight,widths,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun _ _ => left_zero _ _ _ _)

lemma high_delay (p : ℕ) (h : above p s) : delayWeight p w s = w^(zeroRows s).card := by
  have e : (widths s).map (indicator p w) = (widths s).map (fun _ => w) := by
    apply Multiset.map_congr rfl
    intro n hn
    obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hn
    exact ite_eq_left (h _ hc)
  rw [delayWeight,e,Multiset.map_const',Multiset.prod_replicate,zero_widths]

lemma active_delay (hp : 0<p) (h : positive t ≠ 0) :
    (markSideL p l w t).coeff 1 =
      l^(direct t).card*delayTerm p l w (positive t)*delayWeight p w t := by
  rw [markSideL,linear_product,linear_product,eval_mul,eval_mul,eval_pow,eval_pow,
    eval_add,eval_one,eval_X,add_zero,one_pow,bright_zero l w p h,dark_weight]
  simp [selector,hp.ne',delayTerm]

lemma Singular.delay_equal (m : Singular s t u v) (hp : 0<p) (h : positive t ≠ 0)
    (a : State.above p s) (b : State.above p u) (c : positive t=positive v) :
    w*w^(zeroRows s).card*(markSideL p l w t).coeff 1 =
      w*w^(zeroRows u).card*(markSideL p l w v).coeff 1 := by
  have e := congrArg (fun l => (l.map (indicator p w)).prod) (packet_weights m.compare m.lit)
  simp only [Multiset.map_add,Multiset.prod_add] at e
  change delayWeight p w s * delayWeight p w t = delayWeight p w u * delayWeight p w v at e
  rw [high_delay w p a,high_delay w p b] at e
  rw [active_delay l w hp h,active_delay l w hp (m.bright h),c,m.direct_size]
  linear_combination w*l^(direct v).card*delayTerm p l w (positive v)*e

lemma bare_payload (a : above (p+1) s) :
    payload p l (zeroRows s)=0 := by
  apply Multiset.map_eq_zero.mpr
  apply Multiset.eq_zero_of_forall_notMem
  intro c hc
  obtain ⟨hc,e⟩ := Multiset.mem_filter.mp hc
  have := a c hc
  omega

lemma fall_read (a : above (p+1) s) (h : rich l s) (k : rich l t) :
    Reads (fun w => fall p l w s*w^(zeroRows s).card*visibleR p l w t)
      (payload p l (zeroRows s+zeroRows t)) := by
  rw [payload_add,bare_payload l a]
  simpa only [add_zero,fall] using
    ((reads_linear (sub_pos.mpr h.hi) (next_nonnegative l p h)).mul
      (reads_power (zeroRows s).card)).mul (reads_selected p k)

lemma Singular.smaller (m : Singular s t u v) (hp : 0<p) (h : positive t ≠ 0)
    (a : State.above (p+1) s) (c : positive t=positive v) :
    group (zeroRows s+zeroRows t) p = group (zeroRows u+zeroRows v) p := by
  have b := (m.above h _).mp a
  obtain ⟨l,hs,ht,hu,hv,k⟩ := sampling s t u v
  apply sample_rows k
  apply (fall_read l a hs ht).equal (fall_read l b hu hv)
  intro w
  have e := congrArg (fun f : Uni => w*f.coeff 1) (filter_eq p l w m.compare m.lit hp hs.1)
  rw [lower_roof l w a hp m.es _ (active_short h _),
    lower_roof l w b hp m.eu _ (active_short (m.bright h) _),
    m.delay_equal l w hp h a.weaken b.weaken c] at e
  exact add_right_cancel e

end D7.State
