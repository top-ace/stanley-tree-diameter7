import D7.ZeroSoloCounts

/-!
# The three extra terms with only one positive child

The two ordinary-to-third products that were previously below the
cutoff can now survive, as can the third-to-third product. Their
values need only the positive row and the known side counts.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

variable (x z a : ℚ)

def rareEntry (s : Trunk.Side) := (0:ℚ)^(direct s).card * revZero x z a 0 s

def rarePart (s t : Trunk.Side) := a *
  (rareEntry x z a s * reversedThird x z 0 t +
    reversedThird x z 0 s * rareEntry x z a t -
      reversedThird x z 0 s * reversedThird x z 0 t)

lemma third_shape (s : Trunk.Side) :
    reversedThird x z 0 s = ((positive s).map (topLit x z 0)).prod * (-1:ℚ)^(zeroRows s).card := by
  have e : (zeroRows s).map (topDark x z 0) = (zeroRows s).map (fun _ => (-1:ℚ)) := by
    apply Multiset.map_congr rfl
    intro c hc
    simp [topDark,zero_pow (zero_size hc).ne',terminalProd,Multiset.map_const']
  simp [reversedThird,e,terminalProd,Multiset.map_const']

lemma rare_shape (s : Trunk.Side) :
    rareEntry x z a s = (0:ℚ)^(direct s).card *
      (((positive s).map (flippedLit x z 0)).prod * a^(zeroRows s).card) := by
  have h : flippedDark x z a 0 0 = fun _ => a := by
    funext c
    simp [flippedDark,terminalProd,Multiset.map_const']
  by_cases hd : direct s=0
  · simp [rareEntry,revZero,flippedBase,h,hd,terminalProd,Multiset.map_const']
  rw [rareEntry,zero_pow (mt Multiset.card_eq_zero.mp hd),zero_mul,zero_mul]

variable {s t u v : Trunk.Side}

lemma rare_equal (e : SoloMatch s t u v) : rarePart x z a s t = rarePart x z a u v := by
  simp only [rarePart,rare_shape,third_shape,e.darkA,e.darkB,e.directA,e.directB,e.child,
    e.lhs.other,e.rhs.other]

lemma rare_limit (h : Solo s t) (hs : BarePair s t) :
    barPair x z a 0 s t = x^2 * testMass x z a s t + rarePart x z a s t := by
  have l : effective s+(positive t).card-1=(direct s).card := by
    simp [effective,h.one,h.other]
  have r : (positive s).card+effective t-1=(direct t).card := by
    rw [effective,h.one,h.other,Multiset.card_zero]
    omega
  have hs' : effective s ≠ 0 := by simp [effective,h.one]
  have ht' : (positive t).card = 0 := by simp [h.other]
  have q := sum_adjustment x z a t
  rw [ht',pow_zero,mul_one] at q
  rw [barPair,l,r,h.one,ht',add_zero,Nat.sub_self,pow_zero,pow_one,zero_mul,add_zero,
    zero_mul,add_zero,one_mul,one_mul,flip_limit _ _ _ hs.1,flip_limit _ _ _ hs.2,
    ite_eq_right hs',zero_add,rarePart,rareEntry,rareEntry,testMass,clean_lit h.active _,
    ←q,selected_factor,selected_factor,h.one,ht',pow_zero,pow_one]
  ring

theorem SoloMatch.mass_pair (e : SoloMatch s t u v) : MassPair s t u v := by
  refine ⟨e.compare,congrArg₂ (·+·) e.darkA e.darkB,by rw [e.child,e.lhs.other,e.rhs.other],?_⟩
  intro x z a hx ha
  have h := e.high x z a ha
  rw [rare_limit _ _ _ e.lhs e.first,rare_limit _ _ _ e.rhs e.second,rare_equal _ _ _ e] at h
  exact mul_left_cancel₀ (pow_ne_zero _ hx) (add_right_cancel h)

end D7.Zero
