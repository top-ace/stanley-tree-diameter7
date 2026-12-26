import D7.ZeroPrivateTypes

/-!
# The opposite centre has only zero children

The first variation fixes the positive root types. The augmented row
sum then removes all private and zero-child terminals from the terminal
pool, leaving the complete list below the positive children. These are
precisely the factors needed for the singleton-order correction.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

def lowerLabels (s : Trunk.Side) := ((positive s).map Prod.snd).sum

variable {s t u v : Trunk.Side}

lemma Quiet.empty_transfer (e : Quiet s t u v) (ht : zeroRows t≠0) (h : State.effective t=0) :
    State.effective v=0 := by
  have k := e.positive_degree ht
  rw [effective_degree,effective_degree,e.counts] at k
  exact (add_right_cancel k).symm.trans h

lemma Quiet.private_sum (e : Quiet s t u v) (ht : zeroRows t≠0) :
    direct s + (zeroRows t).sum = direct u + (zeroRows v).sum := by
  have k := congrArg Multiset.sum (e.read ht).2
  rw [jointRows,jointRows,Multiset.sum_cons,Multiset.sum_cons,
    private_split e.left,private_split e.symm.left,e.root_labels ht,
    add_right_comm,add_right_comm (direct u)] at k
  exact add_right_cancel k

lemma terminal_private (h : zeroRows s=0) : terminals s=direct s + lowerLabels s := by
  rw [terminals,tip_split,h,Multiset.sum_zero,zero_add]
  rfl

lemma terminal_empty (h : effective t=0) : terminals t=(zeroRows t).sum := by
  obtain ⟨l,r⟩ := effective_zero h
  simp [terminals,tip_split,l,r]

lemma Quiet.lower_labels (e : Quiet s t u v) (ht : zeroRows t≠0) (h : State.effective t=0) :
    lowerLabels s=lowerLabels u := by
  have k := e.trees.tips
  rw [terminal_private e.empty,terminal_private e.empty',terminal_empty h,
    terminal_empty (e.empty_transfer ht h),add_right_comm,add_right_comm (direct u),
    e.private_sum ht] at k
  exact add_left_cancel k

variable (x z a : ℚ)

def selectedRoots (s : Trunk.Side) :=
  ((litKinds s).map fun p => x*z^p.2).prod * terminalProd x z (lowerLabels s)

def thirdRoots (s : Trunk.Side) :=
  ((litKinds s).map fun p => (0:ℚ)^(p.1-1)+x*z^p.2).prod * terminalProd x z (lowerLabels s)

lemma isolated_selected (hs : zeroRows s=0) :
    revOne x z a 0 s = selectedRoots x z s * terminalProd x z (direct s) := by
  rw [rev_one_zero,selectedRoots,litKinds,Multiset.map_map,lowerLabels,←packet_terminals,
    terminalMass,packet,Multiset.map_cons,Multiset.prod_cons,Multiset.map_map,hs]
  simp only [darkFactors,Multiset.map_zero,Multiset.prod_zero,mul_one,Function.comp_def,childType]
  ring

lemma isolated_third (hs : zeroRows s=0) : reversedThird x z 0 s = thirdRoots x z s := by
  rw [third_shape,hs,Multiset.card_zero,pow_zero,mul_one,thirdRoots,litKinds,Multiset.map_map,
    lowerLabels,←packet_terminals]
  unfold topLit
  rw [Multiset.prod_map_mul]
  rfl

lemma empty_selected (h : effective t=0) :
    revOne x z a 0 t = darkFactors x z a (zeroRows t) := by
  obtain ⟨l,r⟩ := effective_zero h
  simp [rev_one_zero,terminalMass,packet,l,r,terminalProd]

def unresolved (s t : Trunk.Side) :=
  terminalProd x z (direct s) *
    (a^(zeroRows t).card + x*z^leaves t*darkFactors x z a (zeroRows t))

lemma private_reading (hs : Seat.Isolated s) (hp : positive s≠0) (h : effective t=0) :
    mixedReversal x z a 0 s t = x*selectedRoots x z s*unresolved x z a s t +
      a*(0:ℚ)^((positive s).card-1)*thirdRoots x z s*a^(zeroRows t).card := by
  have hc := Multiset.card_pos.mpr hp
  have he : effective s ≠ 0 := by unfold effective;omega
  rw [mixedReversal,zero_pow hc.ne',mul_zero,zero_mul,zero_mul,add_zero,h,add_zero,
    flip_limit _ _ _ hs.1,ite_eq_right he,zero_add,lit_limit,singleCorrection,ite_eq_left h,
    isolated_selected _ _ _ hs.2,isolated_third _ _ hs.2,empty_selected _ _ _ h,
    rev_zero_zero _ _ _ h,unresolved]
  ring

end D7.Zero
