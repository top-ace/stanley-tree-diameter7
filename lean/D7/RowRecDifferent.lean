import D7.RowRecUnion
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Different profiles: obtaining the first order from actual rows

A uniform bound on the degree of the input shows that moments below the
length of the shorter side already suffice for its whole G polynomial.
The alternative is a least order h, common to all rational directions.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

lemma formal_G_ext {A U : Side} (h : ∀ x : ℕ → ℚ, G x A=G x U) : G labels A=G labels U := by
  ext1
  apply Finsupp.ext
  intro i
  apply MvPolynomial.funext
  intro x
  have e : (MvPolynomial.eval x) ∘ labels = x := funext fun _ => MvPolynomial.eval_X _
  rw [←coeff_map,←coeff_map,specialize_G,specialize_G,e,h]

lemma G_from_jets {A U : Side} {z : ℕ → ℚ}
    (same : profile A=profile U) (low : earlier z A U A.card) :
    G (direction z) A=G (direction z) U := by
  have hs : A.card=U.card := by rw [←profile_card,←profile_card U,same]
  rw [G,G]
  congr 1
  change (input z A).divX=(input z U).divX
  ext i j
  rw [←jet_coeff,←jet_coeff,jet_div,jet_div]
  rcases lt_or_ge j A.card with lt|ge
  · have hh := jet_before same low j lt
    rw [jet_sub,sub_eq_zero] at hh
    rw [hh]
  · rw [high_div_zero z A ge,high_div_zero z U (by omega)]

theorem G_from_lower {A U : Side} (same : profile A=profile U)
    (low : ∀ z, earlier z A U A.card) : G labels A=G labels U := by
  apply formal_G_ext
  intro x
  let z := fun i => x i-1
  have he : (evalRingHom (1:ℚ)) ∘ direction z=x := by
    funext i
    change eval 1 (direction z i)=_
    simp [direction,displacement,eval_mul,z]
  have h := congrArg (Polynomial.map (evalRingHom 1)) (G_from_jets same (low z))
  rwa [specialize_G,specialize_G,he] at h

structure DifferentData (A B U V : Side) : Prop where
  left : profile A=profile U
  right : profile B=profile V
  distinct : profile A≠profile B
  positiveA : ∀ p ∈ profile A, 0<p
  positiveB : ∀ p ∈ profile B, 0<p
  nonempty : 0<A.card
  ordered : A.card≤B.card
  labelsA : ∀ p, (group A p).sum=(group U p).sum
  labelsB : ∀ p, (group B p).sum=(group V p).sum
  productEq : G labels A*G labels B=G labels U*G labels V

def detects (A B U V : Side) (h : ℕ) : Prop :=
  0<h ∧ ∃ z p, change z A U h p≠0 ∨ change z B V h p≠0

structure ChangeOrder (A B U V : Side) (h : ℕ) : Prop where
  lower : 2≤h
  upper : h<A.card
  lowA : ∀ z, earlier z A U h
  lowB : ∀ z, earlier z B V h
  seen : ∃ z p, change z A U h p≠0 ∨ change z B V h p≠0

variable {A B U V : Side} {h : ℕ}

theorem DifferentData.cases (e : DifferentData A B U V) :
    (G labels A=G labels U ∧ G labels B=G labels V) ∨ ∃ h, ChangeOrder A B U V h := by
  classical
  by_cases equal : G labels A=G labels U
  · have hG := e.productEq
    rw [←equal] at hG
    exact Or.inl ⟨equal,mul_left_cancel₀ (G_nonzero e.nonempty) hG⟩
  have he : ∃ h, h<A.card ∧ detects A B U V h := by
    by_contra bad
    apply equal
    apply G_from_lower e.left
    intro z j hj lt p
    by_contra hn
    exact bad ⟨j,lt,hj,z,p,Or.inl hn⟩
  let i := Nat.find he
  obtain ⟨hi,pos,seen⟩ := Nat.find_spec he
  have first : 2 ≤ i := by
    by_contra! small
    have h₁ : Nat.find he=1 := by change Nat.find he<2 at small; omega
    obtain ⟨z,p,hp⟩ := seen
    rw [h₁] at hp
    exact hp.elim (fun hn => hn (first_from_labels z e.labelsA p))
      (fun hn => hn (first_from_labels z e.labelsB p))
  refine Or.inr ⟨i,first,hi,?_,?_,seen⟩
  · intro z j hj lt p
    by_contra hn
    exact (Nat.find_min he lt) ⟨lt.trans hi,hj,z,p,Or.inl hn⟩
  · intro z j hj lt p
    by_contra hn
    exact (Nat.find_min he lt) ⟨lt.trans hi,hj,z,p,Or.inr hn⟩

def Cross (L M : Multiset ℕ) (h : ℕ) (f g : ℕ → ℚ) : Prop :=
  (column L h f).divX * (base M).divX + (base L).divX * (column M h g).divX=0

theorem DifferentData.initial_cross (e : DifferentData A B U V)
    (o : ChangeOrder A B U V h) (z : ℕ → ℚ) :
    Cross (profile A) (profile B) h (entries z A U h) (entries z B V h) := by
  have hu := jet_before e.left (o.lowA z)
  have hv := jet_before e.right (o.lowB z)
  have he : trim z (input z A-input z U)*trim z (input z B) +
      trim z (input z U)*trim z (input z B-input z V)=0 := by
    rw [trim_sub,trim_sub]
    linear_combination trim_product z e.productEq
  have hc := congrArg (jet h) he
  have hp : 0<h := lt_of_lt_of_le (by decide : 0<2) o.lower
  rw [jet_add,mul_comm (trim z (input z A-input z U)),jet_start (trim_before z hu),
    jet_start (trim_before z hv),trim_base,trim_base,trim_first z hu,trim_first z hv,
    normalized_jet e.left hp (o.lowA z),normalized_jet e.right hp (o.lowB z),
    jet_zero,←e.left,mul_comm] at hc
  exact hc

end D7.RowRec
