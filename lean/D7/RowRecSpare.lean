import D7.RowRecResidue

/-!
# Excluding spare positions when there are two occupied sizes

The zeroth moment makes the two coefficients opposite. Positivity of
the sizes makes the value of their combined column at v=0 nonzero.
An extra singleton or an extra occurrence would force the opposite.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {L : Multiset ℕ} {j l p x y : ℕ} {f g c : ℕ → ℚ} {T : Poly}

lemma fractions_active (L : Multiset ℕ) (k : ℕ) (f : ℕ → ℚ) (v : ℚ) :
    fractions L k f v = ∑ p ∈ active L f, f p/(v+p)^k := by
  symm
  apply Finset.sum_filter_of_ne
  intro p _ h he
  exact h (by rw [he,zero_div])

lemma Obstruction.opposite (e : Obstruction L j l f g c T)
    (hxy : x ≠ y) (ha : active L c={x,y}) : c y = -c x := by
  have ht := e.limit
  have h := e.moments 0 (by omega)
  rw [←active_sum,ha,Finset.sum_pair hxy] at h
  exact eq_neg_of_add_eq_zero_right (by simpa using h)

theorem Obstruction.nonzero_constant (e : Obstruction L j l f g c T)
    (hxy : x ≠ y) (ha : active L c={x,y}) : eval 0 (column (L+L) (j+l) c) ≠ 0 := by
  obtain ⟨hxm,hxc⟩ := active_mem.mp (show x ∈ active L c by rw [ha]; simp)
  have hym := (active_mem.mp (show y ∈ active L c by rw [ha]; simp)).1
  have pos : ∀ p ∈ L+L, 0<p := fun p hp =>
    e.positive p ((Multiset.mem_add.mp hp).elim id id)
  have hv : regular (L+L) 0 := fun p hp => by rw [zero_add]; exact (Nat.cast_pos.mpr (pos p hp)).ne'
  have hs : active (L+L) c = {x,y} := by simpa [active] using ha
  rw [column_eval _ _ _ e.both 0 hv,fractions_active,hs,Finset.sum_pair hxy,
    e.opposite hxy ha,zero_add,zero_add,neg_div,←sub_eq_add_neg]
  apply mul_ne_zero (base_at_zero pos)
  have hx := (Nat.cast_pos.mpr (e.positive x hxm) : 0 < (x:ℚ))
  have hy := (Nat.cast_pos.mpr (e.positive y hym) : 0 < (y:ℚ))
  intro hz
  have he := (div_eq_div_iff (pow_ne_zero _ hx.ne') (pow_ne_zero _ hy.ne')).mp
    (sub_eq_zero.mp hz)
  exact hxy (Nat.cast_injective ((pow_left_inj₀ hx.le hy.le
    (add_pos e.start (e.start.trans_le e.order)).ne').mp (mul_left_cancel₀ hxc he).symm))

lemma Obstruction.silent (e : Obstruction L j l f g c T) (hp : p ∈ L)
    (left : eval (-(p:ℚ)) (column L j f)=0)
    (right : eval (-(p:ℚ)) (column L l g)=0) (sum : eval (-(p:ℚ)) T=0) :
    eval 0 (column (L+L) (j+l) c)=0 := by
  have hP := at_root ((dvd_pow_self (lin p) (Multiset.count_ne_zero.mpr hp)).trans factor_dvd)
  have hT := congrArg (eval (-(p:ℚ))) e.total
  have he := congrArg (eval (-(p:ℚ))) (cross_reduced e.cross e.total)
  simp only [eval_add,eval_mul,eval_sub,eval_C,hP,left,right,sum,mul_zero,
    add_zero,sub_zero,zero_sub] at hT he
  linear_combination hT + he

lemma Obstruction.no_small (e : Obstruction L j l f g c T) (hp : p ∈ L)
    (h0 : eval 0 (column (L+L) (j+l) c) ≠ 0) : j ≤ L.count p := by
  by_contra! lt
  have hf := e.left p lt
  have hg := e.right p (lt.trans_le e.order)
  have hc := short_total e.total e.both (lt.trans_le (Nat.le_add_right _ _)) (Or.inl hf)
  apply h0
  apply e.silent hp
  · rw [read_root _ _ hp,hf,zero_mul]
  · rw [read_root _ _ hp,hg,zero_mul]
  have hw : lin p^(L.count p + L.count p) ∣ column (L+L) (j+l) c := by
    rw [←Multiset.count_add]
    exact inactive_dvd hc
  have he : lin p^(L.count p + L.count p) ∣ base L*T := by
    rw [e.total]
    apply dvd_add hw
    rw [pow_add]
    exact mul_dvd_mul (inactive_dvd hf) (inactive_dvd hg)
  rw [base_split L p,pow_add,mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero _
    (show lin p≠0 from X_add_C_ne_zero _))] at he
  have hz := at_root ((dvd_pow_self _ (Multiset.count_ne_zero.mpr hp)).trans he)
  rw [eval_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (others_nonzero _ _)

lemma Obstruction.no_spare (e : Obstruction L j l f g c T) (hp : p ∈ L)
    (h0 : eval 0 (column (L+L) (j+l) c) ≠ 0) (lt : L.count p < j+l) : L.count p≤l := by
  by_contra! hl
  apply h0
  apply e.silent hp _ _ (e.spare_zero hl lt)
  · rw [read_root _ _ hp,kernel,eval_mul,eval_pow,lin_zero,
      zero_pow (Nat.sub_pos_of_lt (e.order.trans_lt hl)).ne',zero_mul,mul_zero]
  · rw [read_root _ _ hp,kernel,eval_mul,eval_pow,lin_zero,
      zero_pow (Nat.sub_pos_of_lt hl).ne',zero_mul,mul_zero]

end D7.RowRec
