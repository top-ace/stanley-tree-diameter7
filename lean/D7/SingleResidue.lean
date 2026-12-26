import D7.SingleLocal

/-! # The marked term cannot have the same coefficient pair -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero

variable {F : Type} [Field F]

lemma ratio_obstruction {f g w : RatY F} {a b c d : F}
    (h : Ratio f a a) (k : Ratio g b b) (j : Ratio w c d) (hd : d≠0)
    (e : f*w=g*(w-1)) : a=0 := by
  have p := h.mul j
  rw [e] at p
  have t := k.mul (j.sub (show Ratio (1:RatY F) 1 0 by simpa [constY] using fixed_ratio (1:F)))
  obtain ⟨m,n⟩ := p.unique t
  have ab : a=b := by
    apply mul_right_cancel₀ hd
    linear_combination n-m
  rw [←ab] at m
  linear_combination m

lemma marked_obstruction {b k : Kind} (hb : 0<b.1) (hk : 0<k.1) {D : LabelField}
    (h : EqualPair ((localVar b b*constY D)*typeShare (scaleY b) (scaleZ b) k)) : D=0 := by
  let _ := label_char_zero
  obtain ⟨m,hm,e⟩ := local_main hb
  have p : Ratio (localVar b b*constY D) (m*D) (m*D) := by
    simpa using e.mul (fixed_ratio D)
  obtain ⟨a,ha⟩ := h
  have hd : scalar b k*(k.1:LabelField)≠0 :=
    mul_ne_zero (scalar_ne _ _) (Nat.cast_ne_zero.mpr hk.ne')
  have w : edgeWeight (scaleY b) (scaleZ b) k≠1 :=
    scale_regular hb _ _ (Nat.add_pos_left hk _)
  have r := ratio_obstruction p ha (scale_jet b k) hd (by
    rw [mul_assoc (localVar b b*constY D),typeShare,response,div_mul_cancel₀ _ (sub_ne_zero.mpr w)])
  exact (mul_eq_zero.mp r).resolve_left hm

variable {s t u v : Trunk.Side} {j : Tag}

lemma Linked.marked_pair (e : Linked s t u v j) :
    let b := centreType t
    let D := 2*(tipShares (scaleB b) (direct t)-tipShares (scaleB b) (direct v))
    EqualPair ((localVar b b*constY D)*typeShare (scaleY b) (scaleZ b) (childType j)) := by
  let b := centreType t
  let y := scaleY b
  let z := scaleZ b
  have r : regularEdge y z := scale_regular (centre_positive e.trees.right)
  have q := e.signal_eq y z r (scaleY_ne b).1 (scaleY_ne b).2
  have h := (local_sum b (network_ok u e.trees.right')).sub
    (local_sum b (network_ok s e.trees.right))
  simp only [signal,linkedCorrection,entry,marked,←e.identify] at q
  let D := 2*(tipShares (scaleB b) (direct t)-tipShares (scaleB b) (direct v))
  have hd : constY D=2*(tipShares z (direct t)-tipShares z (direct v)) := by
    simp only [z,local_tips,D,constY,map_mul,map_sub,map_ofNat]
  change EqualPair ((localVar b b*constY D)*typeShare y z (childType j))
  rw [hd,localVar]
  convert h using 1
  change formalY^2*variance (typeShare y z (centreType t)) *
    (2*(tipShares z (direct t)-tipShares z (direct v)))*typeShare y z (childType j) =
    formalY^2*squares y z (network u v)-formalY^2*squares y z (network s t)
  linear_combination formalY^2*q

end D7.Single
