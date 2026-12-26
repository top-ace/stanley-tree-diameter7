import D7.ZeroPrivateEmpty

/-!
# Marking the isolated centre among equal-sized rows

The extra leading contribution depends only on the pooled labels
already determined. Combine the remaining equality with the product
on all augmented rows. The difference of the two candidate private
terminal products is multiplied by a strictly positive scalar.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side} {x z a : ℚ}

lemma dark_positive (hx : 0<x) (hz : 0<z) (ha : 0<a) (M : Multiset Row) :
    0 < darkFactors x z a M := by
  apply rational_prod_pos
  intro c _
  exact add_pos (mul_pos hx (terminal_positive x z hx hz c)) ha

lemma root_positive (hx : 0<x) (hz : 0<z) (s : Trunk.Side) :
    0 < selectedRoots x z s :=
  mul_pos (rational_prod_pos _ _ (by intros;positivity)) (terminal_positive x z hx hz _)

lemma Quiet.unresolved_eq (e : Quiet s t u v) (ht : zeroRows t≠0) (h : State.effective t=0)
    (hx : 0<x) (hz : 0<z) (ha : (z-1)*a=1+x) :
    unresolved x z a s t = unresolved x z a u v := by
  have k := e.high _ _ _ ha
  have k1 : selectedRoots x z s=selectedRoots x z u := by
    rw [selectedRoots,selectedRoots,e.near_lit ht,e.lower_labels ht h]
  have k2 : thirdRoots x z s=thirdRoots x z u := by
    rw [thirdRoots,thirdRoots,e.near_lit ht,e.lower_labels ht h]
  have k3 : (positive s).card=(positive u).card := by
    simpa only [litKinds,Multiset.card_map] using congrArg Multiset.card (e.near_lit ht)
  rw [private_reading _ _ _ e.left e.active h,
    private_reading _ _ _ e.symm.left e.symm.active (e.empty_transfer ht h),
    k1,k2,k3,e.counts] at k
  exact mul_left_cancel₀ (mul_pos hx (root_positive hx hz u)).ne' (add_right_cancel k)

lemma expanded_joint (x z a : ℚ) (hs : Seat.Isolated s) (t : Trunk.Side) :
    darkFactors x z a (jointRows s t) =
      (x*terminalProd x z (direct s)*terminalProd x z ((positive s).map Prod.fst) + a) *
      darkFactors x z a (zeroRows t) := by
  rw [jointRows,darkFactors,Multiset.map_cons,Multiset.prod_cons,←darkFactors,darkMass,
    private_split hs,terminal_join,mul_assoc]

lemma positive_mark {P Q D E H A L b : ℚ} (hp : 0<P) (hd : 0<E) (hh : 0<H)
    (ha : 0<A) (hl : 0<L) (hb : 0<b)
    (f : P*(A+b*D) = Q*(A+b*E)) (g : (H*P+L)*D=(H*Q+L)*E) : P=Q := by
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ (show A*(H*P+L)+b*L*E ≠ 0 from ?_)
  · linear_combination (H*P+L)*f-b*P*g
  positivity

theorem Quiet.direct_samples (e : Quiet s t u v) (ht : zeroRows t≠0) (h : State.effective t=0)
    (hx : 0<x) (hz : 0<z) (ha : 0<a) (he : (z-1)*a=1+x) :
    terminalProd x z (direct s) = terminalProd x z (direct u) := by
  have f := e.unresolved_eq ht h hx hz he
  rw [unresolved,unresolved,e.counts,(e.read ht).1] at f
  have g := congrArg (darkFactors x z a) (e.read ht).2
  rw [expanded_joint _ _ _ e.left,expanded_joint _ _ _ e.symm.left,e.root_labels ht,
    mul_right_comm x,mul_right_comm x (terminalProd x z (direct u))] at g
  exact positive_mark (terminal_positive _ _ hx hz _) (dark_positive hx hz ha _)
    (mul_pos hx (terminal_positive _ _ hx hz _)) (pow_pos ha _) ha
    (mul_pos hx (pow_pos hz _)) f g

end D7.Zero
