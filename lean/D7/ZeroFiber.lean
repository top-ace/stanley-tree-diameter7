import D7.Comparison
import D7.ZeroBasic

/-!
# Specializing the full three-state sum to the weighted zero forest

The value at x = z = 0 is computed in the two-variable polynomial
ring, using g = Y X and v = -1-X.  This avoids divisions even when a
message vanishes.  Injectivity of X ↦ Y X removes the auxiliary scale.
-/
noncomputable section
open Polynomial
namespace D7.Trunk
open D7.Zero

def widths (s : Side) : Weights := (zeroRows s).map Multiset.card
def degree (s : Side) := (active s).card

lemma widths_positive (s : Side) : Positive (widths s) := by
  intro p hp
  obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp hp
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hr
  exact Multiset.card_pos.mpr (Multiset.mem_filter.mp (Multiset.mem_filter.mp hb).1).2

lemma widths_cons (b : Limb) (s : Side) :
    widths (b ::ₘ s) = if b≠0 ∧ label b=0 then (row b).card ::ₘ widths s else widths s := by
  by_cases h : row b=0
  · have he : b≠0 → label b≠0 := by
      intro hn hl
      apply hn
      exact tag_injective ((show tag b=(0,0) from Prod.ext hl h).trans tag_nil.symm)
    by_cases k : b=0
    · subst b; simp [widths,zeroRows,children,nil_row]
    simp [widths,zeroRows,children,h,he k]
  have k : b≠0 := by rintro rfl; exact h nil_row
  by_cases l : label b=0 <;> simp [widths,zeroRows,children,h,k,l]

def Y : B := C (X : R)
def scale : B →+* B := compRingHom (X * Y)

lemma scale_X : scale X=X*Y := X_comp
lemma scale_C (a : R) : scale (C a)=C a := C_comp

lemma scale_injective : Function.Injective scale := by
  intro f g h
  have hz : (f-g).comp (X * Y)=0 := by
    change scale (f-g)=0
    rw [map_sub,h,sub_self]
  rcases comp_eq_zero_iff.mp hz with eq|⟨_,eq⟩
  · exact sub_eq_zero.mp eq
  have hc := congrArg (fun f : B => f.coeff 1) eq
  simp [Y] at hc

def vec (n : ℕ) (a : Edges.Shape n) :=
  State.message 0 (-1-X) Y 0 (X*Y) n a

lemma tip_states (a : Star) : vec 1 a 0=1 ∧ vec 1 a 2=if a=0 then 0 else Y := by
  let w : State.Vector3 B := fun i => (Multiset.map (fun _ : Unit => State.tip (0:B) i) a).prod
  have hc : vec 1 a = if a.card=0 then State.tip 0 else State.transfer 0 (-1-X) Y (X*Y) w := by
    rfl
  rw [hc]
  by_cases h : a=0
  · subst a
    simp [State.tip]
  have hp : a.card ≠ 0 := mt Multiset.card_eq_zero.mp h
  simp [hp,h,State.transfer,w,State.tip,Multiset.map_const',zero_pow]

def headValue (b : Limb) : B := if label b=0 then Y^(row b).card else 0

lemma limb_entries (b : Limb) : (b.map fun a : Star => vec 1 a 0).prod=1 ∧
    (b.map fun a : Star => vec 1 a 2).prod=headValue b := by
  induction b using Multiset.induction_on with
  | empty => simp [headValue,label,row]
  | cons a b h =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,
      (tip_states a).1,(tip_states a).2,h.1,h.2]
    by_cases ha : a=0
    · simp [headValue,ha,label]
    simp [headValue,ha,Ne.symm ha,label,row,pow_succ,mul_comm,apply_ite (f:=(Y * ·))]

lemma limb_states (b : Limb) (hb : b ≠ 0) :
    vec 2 b 0=1 + X*Y*headValue b ∧ vec 2 b 2=Y*(1-headValue b) := by
  let w : State.Vector3 B := fun i => (b.map (fun a : Star => vec 1 a i)).prod
  have hc : vec 2 b=if b.card=0 then State.tip 0 else State.transfer 0 (-1-X) Y (X*Y) w := by
    rfl
  rw [hc,ite_eq_right (mt Multiset.card_eq_zero.mp hb)]
  have h₀ : w 0=1 := (limb_entries b).1
  have h₂ : w 2=headValue b := (limb_entries b).2
  simp [State.transfer,h₀,h₂]
  ring

def headTerm (s : Side) : R :=
  if leaves s=0 then Zero.head (degree s) (widths s) else 0

lemma side_states (s : Side) :
    (s.map fun b : Limb => vec 2 b 0).prod=scale (P (widths s)) ∧
    (s.map fun b : Limb => vec 2 b 2).prod=C (headTerm s) := by
  induction s using Multiset.induction_on with
  | empty => simp [widths,zeroRows,children,headTerm,leaves,Zero.head,degree,active]
  | cons b s h =>
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons,h.1,h.2]
    by_cases hb : b=0
    · subst b
      have he : vec 2 (0:Limb)=State.tip 0 := rfl
      simp [he,State.tip,widths_cons,headTerm,leaves]
    rw [(limb_states b hb).1,(limb_states b hb).2,widths_cons]
    by_cases hl : label b=0 <;>
      by_cases hs : leaves s=0 <;>
        simp [hb,hl,headValue,headTerm,Zero.head,widths_cons,degree,active,
          show leaves (b ::ₘ s)=leaves s from by simp [leaves,Ne.symm hb],hs,
          factor,scale_X,scale_C,Y,pow_succ] <;> ring

def zeroInv (s t : Side) : B :=
  P (widths s)*P (widths t) + X *
    (C (headTerm s)*P (widths t) + C (headTerm t)*P (widths s) - C (headTerm s*headTerm t))

theorem zero_fibre (s t : Side) :
    State.scaledCore (n:=2) 0 (-1-X) Y 0 (X*Y) s t = Y * scale (zeroInv s t) := by
  let w : Side → State.Vector3 B := fun a => State.side (n:=2) 0 (-1-X) Y 0 (X*Y) a
  have a : w s 0=scale (P (widths s)) := (side_states s).1
  have b : w s 2=C (headTerm s) := (side_states s).2
  have c : w t 0=scale (P (widths t)) := (side_states t).1
  have d : w t 2=C (headTerm t) := (side_states t).2
  change State.joined 0 (-1-X) Y (X*Y) (w s) (w t) = _
  simp [State.joined,Fin.sum_univ_three,State.vertex,State.transfer,
    a,b,c,d,zeroInv,scale_X,scale_C]
  ring

theorem Match.zeroInvariant {s t u w : Side} (m : Match s t u w) :
    zeroInv s t=zeroInv u w := by
  have h := m.core 0 (-1-X) Y 0 (X*Y) (by ring)
  rw [zero_fibre,zero_fibre] at h
  exact scale_injective (mul_left_cancel₀ (C_ne_zero.mpr X_ne_zero) h)

end D7.Trunk
