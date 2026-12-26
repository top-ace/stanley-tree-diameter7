import D7.StateAffected

/-!
# Centre factors after removing the common ordinary contribution

At v = x all positive terminal factors and the ordinary type factors
are common. If a centre is unaffected, the same identity is used
with its reduced factor equal to one.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def reducedHead {K : Type} [CommRing K] (x y z g : K) (s : Side) :=
  if zeroRows s = 0 then 1 else headValue x y z g s

lemma remove_ordinary {K : Type} [CommRing K] (x y z g : K) {s t : Side} (h : bothLit s t) :
    scaledCore (n:=2) x x y z g s t =
      y * typeProduct x y z (twoSides s t) *
      (litTerminals x z s * litTerminals x z t) *
      (reducedHead x y z g s * reducedHead x y z g t) := by
  rw [positive_centres _ _ _ _ _ h.1 h.2,twoJoin,←add_mul,state_decomp,state_decomp,
    twoSides,typeProduct_add,restValue,restValue,reducedHead,reducedHead]
  ring

lemma terminal_lit (x z : ℚ) (s : Side) :
    litTerminals x z s = terminalMass x z (packet s) := by
  rw [litTerminals,terminalMass,packet,Multiset.map_cons,Multiset.prod_cons,
    Multiset.map_map]
  rfl

lemma terminal_lit_both (x z : ℚ) (s t : Side) :
    litTerminals x z s * litTerminals x z t = terminalMass x z (packet s + packet t) := by
  simp [terminal_lit,terminalMass]

variable {s t u w : Side}

lemma regular_heads (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t)
    (x y z g : ℚ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : y*(1+x)+g = z*(1+x+g)) :
    reducedHead x y z g s * reducedHead x y z g t =
      reducedHead x y z g u * reducedHead x y z g w := by
  have e := m.core x x y z g he
  rw [remove_ordinary _ _ _ _ h,remove_ordinary _ _ _ _ ((recognize m).mp h),
    ordinary_eq m h,terminal_lit_both,terminal_lit_both,positive_packets m h hs ht] at e
  have p : 0 < typeProduct x y z (twoSides u w) :=
    rational_prod_pos _ _ (by intros; unfold typeFactor; positivity)
  exact mul_left_cancel₀ (mul_pos (mul_pos hy p) (terminalMass_pos x z hx hz _)).ne' e

lemma affected_iff (m : Match s t u w) (h : bothLit s t)
    (hs : zeroRows s ≠ 0) (ht : zeroRows t ≠ 0) : zeroRows u ≠ 0 ∧ zeroRows w ≠ 0 := by
  have e := congrArg Multiset.card (affected_eq m h)
  by_cases hu : zeroRows u=0 <;> by_cases hw : zeroRows w=0 <;>
    simp [affected,hs,ht,hu,hw] at e ⊢

theorem affected_centres (m : Match s t u w) (h : bothLit s t)
    (hs : zeroRows s ≠ 0) (ht : zeroRows t ≠ 0) : centres s t = centres u w := by
  obtain ⟨hu,hw⟩ := affected_iff m h hs ht
  simpa [centres,affected,hs,ht,hu,hw] using affected_eq m h

lemma affected_head_identity (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t)
    (ds : zeroRows s ≠ 0) (dt : zeroRows t ≠ 0)
    (x y z g : ℚ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : y*(1+x)+g = z*(1+x+g)) :
    headValue x y z g s * headValue x y z g t =
      headValue x y z g u * headValue x y z g w := by
  obtain ⟨du,dw⟩ := affected_iff m h ds dt
  simpa only [reducedHead,ite_eq_right ds,ite_eq_right dt,ite_eq_right du,ite_eq_right dw] using
    regular_heads m h hs ht x y z g hx hy hz he

end D7.State

