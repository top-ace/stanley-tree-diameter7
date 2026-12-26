import D7.RowRecFourMatch

/-!
# Two different cuts of the four matched pairs are impossible

Fix a label supported on rows 1,2 and orient its counts x,y so that
the opposite rows 3,4 have the same counts in that order. If a second
label uses 1,3 or 1,4 then the mixed second moment and the two weighted
identities force a common record across the first cut. The shared label
then gives a common row. Equal and unequal counts are both allowed.
-/

noncomputable section
namespace D7.RowRec

lemma cross_thirteen {x y t s r w A B C D : ℚ} (hy : 0<y) (ht : 0<t) (hs : 0<s)
    (h₁ : x*A+y*B=x*C+y*D) (h₂ : t*A+s*C=r*B+w*D)
    (mix : x*t=y*w) (sum : t+s=r+w) (sq : t^2+s^2=r^2+w^2) : A=D := by
  rcases pair_power sum sq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply mul_left_cancel₀ (mul_pos hy (add_pos ht hs)).ne'
    linear_combination t*h₁+y*h₂-(A-C)*mix
  · have eq := mul_right_cancel₀ ht.ne' mix
    rw [eq] at h₁
    have first : A+B=C+D := by
      apply mul_left_cancel₀ hy.ne'
      linear_combination h₁
    apply mul_left_cancel₀ (add_pos ht hs).ne'
    linear_combination s*first + h₂

lemma cross_fourteen {x y t s r w A B C D : ℚ} (hx : 0<x) (hy : 0<y) (ht : 0<t) (hs : 0<s)
    (h₁ : x*A+y*B=x*C+y*D) (h₂ : t*A+s*D=r*B+w*C)
    (mix : x*t=x*w) (sum : t+s=r+w) : A=C := by
  have hw : w=t := (mul_left_cancel₀ hx.ne' mix).symm
  have hr : r=s := by linarith
  rw [hw,hr] at h₂
  apply mul_left_cancel₀ (add_pos (mul_pos hs hx) (mul_pos hy ht)).ne'
  linear_combination s*h₁ + y*h₂

variable {p i k : ℕ} {a b c d r s t u : Row}

structure Pivot (p i : ℕ) (a b c d r s t u : Row) : Prop where
  sq : Square p a b c d r s t u
  first : i∈a
  second : i∈b
  x : col a i=col t i
  y : col b i=col u i
  prefer : a.count i=b.count i → balanced (four a b c d)

lemma Pivot.base (q : Pivot p i a b c d r s t u) {z : Vector} (hz : z∈tests p) :
    col a i*form z a+col b i*form z b=col a i*form z c+col b i*form z d := by
  obtain ⟨hc,hd,hr,hs⟩ := q.sq.head_zeros q.first q.second
  simpa only [hc,hd,hr,hs,zero_mul,zero_add,add_zero,←q.x,←q.y] using q.sq.weighted i hz

lemma Pivot.cross (q : Pivot p i a b c d r s t u) (k : ℕ) :
    col a i*col a k+col b i*col b k=col a i*col t k+col b i*col u k := by
  obtain ⟨hc,hd,hr,hs⟩ := q.sq.head_zeros q.first q.second
  simpa only [hc,hd,hr,hs,zero_mul,zero_add,add_zero,←q.x,←q.y,col_form] using
    q.sq.mixed i (coordinate k)

lemma Pivot.forbid13 (q : Pivot p i a b c d r s t u) (ha : k∈a)
    (hb : k∉b) (hc : k∈c) (hd : k∉d) : False := by
  have hr := q.sq.no_share (by simp [four]) (by simp [four]) q.sq.ar ha
  have ht := q.sq.no_share (by simp [four]) (by simp [four]) q.sq.ct hc
  have hu : i∈u := col_nonzero (q.y ▸ (col_pos q.second).ne')
  apply q.sq.forbid (by simp [four]) (by simp [four]) q.sq.du q.first hu
  intro z hz
  have h₁ := q.sq.weighted k hz
  have h₂ := q.cross k
  have h₃ := q.sq.first k
  have h₄ := q.sq.second k
  simp only [col_zero hb,col_zero hd,col_zero hr,col_zero ht,zero_mul,mul_zero,
    zero_add,add_zero,zero_pow (by decide : 2≠0)] at h₁ h₂ h₃ h₄
  exact cross_thirteen (col_pos q.second) (col_pos ha) (col_pos hc)
    (q.base hz) h₁ h₂ h₃ h₄

lemma Pivot.forbid14 (q : Pivot p i a b c d r s t u) (ha : k∈a)
    (hb : k∉b) (hc : k∉c) (hd : k∈d) : False := by
  have hr := q.sq.no_share (by simp [four]) (by simp [four]) q.sq.ar ha
  have hu := q.sq.no_share (by simp [four]) (by simp [four]) q.sq.du hd
  have ht : i∈t := col_nonzero (q.x ▸ (col_pos q.first).ne')
  apply q.sq.forbid (by simp [four]) (by simp [four]) q.sq.ct q.first ht
  intro z hz
  have h₁ := q.sq.weighted k hz
  have h₂ := q.cross k
  have h₃ := q.sq.first k
  simp only [col_zero hb,col_zero hc,col_zero hr,col_zero hu,zero_mul,mul_zero,
    zero_add,add_zero] at h₁ h₂ h₃
  exact cross_fourteen (col_pos q.first) (col_pos q.second) (col_pos ha) (col_pos hd)
    (q.base hz) h₁ h₂ h₃

theorem Pivot.common_cut (q : Pivot p i a b c d r s t u) (ha : k∈a) : k∈b := by
  by_contra hb
  have he := q.sq.hit_pattern ha
  rw [ite_eq_right hb] at he
  by_cases hc : k∈c
  · have hd : k∉d := fun h => by rw [ite_eq_left hc,ite_eq_left h] at he; omega
    exact q.forbid13 ha hb hc hd
  · have hd : k∈d := by by_contra h; rw [ite_eq_right hc,ite_eq_right h] at he; omega
    exact q.forbid14 ha hb hc hd

end D7.RowRec
