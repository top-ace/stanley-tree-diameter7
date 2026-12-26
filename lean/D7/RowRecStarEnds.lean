import D7.RowRecStarBounds

/-! # The possible neighbour lists at the exceptional isolate -/

noncomputable section
namespace D7.RowRec
open Trunk (degree leaves widths zeroRows positive direct centreType childType children)
open D7.Zero (posStars centreSum typeValue neighbours)

variable {s t u v : Trunk.Side}

lemma no_others {s : Trunk.Side} (hs : (zeroRows s).card=1) (d : degree s=1) :
    (posStars s).card=0 := by
  rw [D7.Zero.active_count,Trunk.zero_widths,hs] at d
  omega

lemma empty_neighbour (y z : ℚ) (h : (posStars s).card=0) : centreSum y z s=0 := by
  have e : (neighbours s).card=0 := by
    rw [D7.Zero.neighbours_card,D7.Zero.active_count,h,zero_add,Nat.sub_self]
  rw [D7.Zero.centre_value,Multiset.card_eq_zero.mp e]
  simp [typeValue]

lemma EdgePoint.short_bare (e : EdgePoint s t u v) (d : degree s=1) (y z : ℚ) :
    centreSum y z s-centreSum y z u=0 := by
  rw [empty_neighbour _ _ (no_others e.edge d),
    empty_neighbour _ _ (no_others e.fst (e.radius.symm.trans d)),sub_self]

lemma EdgePoint.short_lit (e : EdgePoint s t u v) (diff : leaves t≠leaves v)
    (none : (posStars t).card=0) :
    direct s=direct u ∧ 2≤degree s ∧
      centreType t ::ₘ ((positive s).map childType)=centreType v ::ₘ ((positive u).map childType) := by
  have a := (D7.Zero.no_posStars none).1
  have b := (D7.Zero.no_posStars (e.neighbours.symm.trans none)).1
  have h := marked_inner e.toOne
  rw [a,b,add_zero,add_zero] at h
  have nz : positive s≠0 := by
    intro z
    have q : centreType v∈centreType t ::ₘ ((positive s).map childType) := by rw [h];simp
    rw [z,Multiset.map_zero,Multiset.cons_zero,Multiset.mem_singleton] at q
    exact diff (congrArg Prod.snd q.symm)
  have n : 2≤(children s).card := by
    rw [Trunk.zero_child_count,Trunk.zero_widths,e.edge]
    have := Multiset.card_pos.mpr nz
    omega
  refine ⟨?_,by rw [Trunk.degree_eq];omega,h⟩
  rcases State.branching_centres e.trees with ⟨l,_⟩|⟨l,_⟩
  · exact l.2 n
  rw [l.1,Trunk.zero_child_count,b,Trunk.zero_widths,e.snd,Multiset.card_zero] at n
  omega

lemma EdgePoint.lit_charge (e : EdgePoint s t u v) (diff : leaves t≠leaves v)
    (none : (posStars t).card=0) (y z : ℚ) :
    centreSum y z s-centreSum y z u= -y*(z^leaves t-z^leaves v) := by
  obtain ⟨d,_,h⟩ := e.short_lit diff none
  have he := congrArg (typeValue y z) h
  have wt : degree t=1 := by rw [e.far,none]
  have wv := e.other_degree.symm.trans wt
  have k (t : Trunk.Side) (ht : degree t=1) : (centreType t).1=1 := ht
  have l (t : Trunk.Side) : (centreType t).2=leaves t := rfl
  simp only [typeValue,Multiset.map_cons,Multiset.sum_cons,k t wt,k v wv,l,pow_one] at he
  rw [D7.Zero.centre_value,D7.Zero.centre_value,D7.Zero.neighbours_parts,D7.Zero.neighbours_parts,d]
  simp only [typeValue,Multiset.map_add,Multiset.sum_add]
  linear_combination he

lemma regular_two : D7.Zero.RegularShares (2:ℚ) 1 := by
  intro n hn
  exact ⟨by unfold D7.Zero.offFactor;positivity,
    sub_ne_zero.mpr (one_lt_pow₀ (by norm_num) hn.ne').ne⟩

lemma regular_quarter : D7.Zero.RegularShares (1/4:ℚ) (-5/2) := by
  intro n hn
  have p := small_pow hn
  unfold D7.Zero.offFactor D7.Zero.onFactor
  constructor <;> linarith

lemma two_label_ne (diff : leaves t≠leaves v) :
    (3/2:ℚ)^leaves t-(3/2:ℚ)^leaves v≠0 :=
  sub_ne_zero.mpr ((pow_right_strictMono₀ (by norm_num : (1:ℚ)<3/2)).injective.ne diff)

end D7.RowRec
