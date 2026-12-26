import D7.StateMixed

/-!
# A polynomial recording the side of each zero row

For the opposite side the same clearing factors supply only powers
of T and T+1. Thus the non-linear irreducible factors record exactly
the rows on the selected side. A scalar power of two retains the
order of the mixed term before cancellation.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

def reserve (c : Row) : Bi := X^c.card*(X+1)
def reserves (l : Multiset Row) := (l.map reserve).prod
def headScalar (h e : ℕ) : Uni := C ((2:ℚ)^e) * (1+X)^h
def blend (s t : Side) :=
  C (headScalar (Trunk.leaves s) (effective t)) * (crests (zeroRows s) * reserves (zeroRows t))

def clearing (d v : ℚ) (s : Side) := ((widths s).map fun n => d*v^(n+1)).prod

lemma reserve_sample {v d : ℚ} (hv : 0 < v) (hd : 0 < d) (l : Multiset Row) :
    atPair d v (reserves l) = ((l.map Multiset.card).map fun n => d*v^(n+1)).prod *
      ((1+v⁻¹)/d)^l.card := by
  have e (c : Row) :
      atPair d v (reserve c) = d*v^(c.card+1)*((1+v⁻¹)/d) := by
    have he : atPair d v X = v := eval₂_X _ _
    rw [reserve,_root_.map_mul,_root_.map_add,_root_.map_pow,he,_root_.map_one,pow_succ]
    field_simp
  rw [reserves,map_multiset_prod,Multiset.map_map,
    show atPair d v ∘ reserve = fun c => d*v^(c.card+1)*((1+v⁻¹)/d) from funext e,
    Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate,Multiset.map_map]
  rfl

lemma blend_sample {v d : ℚ} (hv : 0 < v) (hd : 0 < d) (s t : Side) :
    atPair d v (blend s t) = clearing d v s * clearing d v t *
      (2^effective t * initialMixed v⁻¹ (1+d) ((1+v⁻¹)/d) s t) := by
  have e (p : Uni) : atPair d v (C p) = eval d p := eval₂_C _ _
  rw [blend,_root_.map_mul,_root_.map_mul,e,headScalar,eval_mul,eval_C,eval_pow,
    eval_add,eval_one,eval_X,crests_sample hv hd,reserve_sample hv hd,initialMixed]
  unfold clearing widths
  ring

variable {s t u w : Side}

lemma clearing_eq (m : Coupled s t u w) (d v : ℚ) :
    clearing d v s * clearing d v t = clearing d v u * clearing d v w := by
  have h := packet_weights m.compare m.lit
  rw [clearing,clearing,clearing,clearing,←Multiset.prod_add,←Multiset.prod_add,
    ←Multiset.map_add,←Multiset.map_add,h]

lemma blend_sample_eq (m : Coupled s t u w) {v d : ℚ} (hv : 0 < v) (hd : 0 < d) :
    (atPair d v (blend s t) = atPair d v (blend u w) ∧
      atPair d v (blend t s) = atPair d v (blend w u)) ∨
    (atPair d v (blend s t) = atPair d v (blend w u) ∧
      atPair d v (blend t s) = atPair d v (blend u w)) := by
  let x := v⁻¹
  let z := 1+d
  let a := (1+v⁻¹)/d
  have hx : 0 < x := inv_pos.mpr hv
  have hz : 0 < z := by unfold z; positivity
  have ha : 0 < a := by unfold a; positivity
  have he : (z-1)*a=1+x := by
    unfold z a x
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
  have top := reverse_pair_poly m hx hz he
  have e := mixed_sum (C x) (C z) (C a) X m (C_ne_zero.mpr hx.ne') top
  have p := mixed_product (C x) (C z) (C a) X m
  simp only [blend_sample hv hd,mul_comm (clearing d v t) (clearing d v s),
    mul_comm (clearing d v w) (clearing d v u),clearing_eq m]
  rcases Edges.pair_eq e p with ⟨h,k⟩|⟨h,k⟩
  · obtain ⟨a₁,a₂⟩ := initial_equal hx hz ha h
    obtain ⟨b₁,b₂⟩ := initial_equal hx hz ha k
    exact .inl ⟨by rw [a₁,a₂],by rw [b₁,b₂]⟩
  obtain ⟨a₁,a₂⟩ := initial_equal hx hz ha h
  obtain ⟨b₁,b₂⟩ := initial_equal hx hz ha k
  exact .inr ⟨by rw [a₁,a₂],by rw [b₁,b₂]⟩

theorem blend_pair (m : Coupled s t u w) :
    (blend s t = blend u w ∧ blend t s = blend w u) ∨
    (blend s t = blend w u ∧ blend t s = blend u w) := by
  apply Edges.pair_eq
  · apply positive_ext
    intro d v hd hv
    rw [_root_.map_add,_root_.map_add]
    rcases blend_sample_eq m (zero_lt_one.trans hv) hd with ⟨e,f⟩|⟨e,f⟩
    · rw [e,f]
    rw [e,f,add_comm]
  apply positive_ext
  intro d v hd hv
  rw [_root_.map_mul,_root_.map_mul]
  rcases blend_sample_eq m (zero_lt_one.trans hv) hd with ⟨e,f⟩|⟨e,f⟩
  · rw [e,f]
  rw [e,f,mul_comm]

end D7.State

