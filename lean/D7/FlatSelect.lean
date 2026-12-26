import D7.FlatJet

/-! # A common line for two differences of the row invariant -/

noncomputable section
open Polynomial
namespace D7.Circle
open RowRec

variable {A B U V : Side} {m n p q : ℕ} {z : ℕ → ℚ} {ζ : ℂ}

lemma bad_index (ne : G labels A ≠ G labels U) :
    ∃ i, (G labels A).coeff i ≠ (G labels U).coeff i := by
  by_contra! e
  apply ne
  ext1
  exact Finsupp.ext e

lemma choose_line (u : G labels A ≠ G labels U) (v : G labels A ≠ G labels V) :
    ∃ x : ℕ → ℚ, G x A≠G x U ∧ G x A≠G x V := by
  obtain ⟨i,hi⟩ := bad_index u
  obtain ⟨k,hk⟩ := bad_index v
  by_contra! all
  apply mul_ne_zero (sub_ne_zero.mpr hi) (sub_ne_zero.mpr hk)
  apply MvPolynomial.funext
  intro x
  have e : (MvPolynomial.eval x) ∘ labels = x := funext fun _ => MvPolynomial.eval_X _
  rw [_root_.map_zero,_root_.map_mul,_root_.map_sub,_root_.map_sub,
    ←coeff_map,←coeff_map,←coeff_map,←coeff_map,specialize_G,specialize_G,specialize_G,e]
  by_cases h : G x A=G x U
  · rw [h,sub_self,zero_mul]
  rw [all x h,sub_self,mul_zero]

def shift (x : ℕ → ℚ) (i : ℕ) := x i-1

lemma least_difference {x : ℕ → ℚ} (same : profile A=profile U) (ne : G x A≠G x U) :
    ∃ k, k<A.card ∧ First (shift x) A U k := by
  classical
  have hx : ∃ k, k<A.card ∧ 0<k ∧ ∃ p, change (shift x) A U k p≠0 := by
    by_contra! h
    have low : earlier (shift x) A U A.card := fun k hk hl => h k hl hk
    have he : (evalRingHom (1:ℚ)) ∘ direction (shift x)=x := by
      funext i
      change eval 1 (direction (shift x) i)=_
      simp [direction,displacement,eval_mul,shift]
    have hs := congrArg (Polynomial.map (evalRingHom 1)) (G_from_jets same low)
    rw [specialize_G,specialize_G,he] at hs
    exact ne hs
  obtain ⟨lt,pos,seen⟩ := Nat.find_spec hx
  refine ⟨Nat.find hx,lt,pos,?_,seen⟩
  intro i hi il p
  by_contra hn
  exact Nat.find_min hx il ⟨il.trans lt,hi,p,hn⟩

def Detect (z : ℕ → ℚ) (w : ℂ) (A U : Side) :=
  ∃ k, Before k (Probe z A-Probe z U) ∧ aeval w (jet k (Probe z A-Probe z U))≠0

lemma detection (ha : Flat A m p) (hu : Flat U m p) (hm : 2≤m) (hp : 0<p)
    (hz : IsPrimitiveRoot ζ m) {x : ℕ → ℚ} (ne : G x A≠G x U) :
    Detect (shift x) (point p ζ) A U := by
  have same : profile A=profile U := ha.trans hu.symm
  obtain ⟨k,lt,hk⟩ := least_difference same ne
  rw [flat_card ha] at lt
  refine ⟨k,?_,lead_column ha hm hp hz hu lt hk⟩
  rw [Probe,Probe,←trim_sub]
  exact trim_before _ (jet_before same hk.2.1)

lemma exclusive (ha : Flat A m p) (hm : 2≤m) (hp : 0<p) (hz : IsPrimitiveRoot ζ m)
    (eq : G labels A * G labels B = G labels U * G labels V)
    (u : Detect z (point p ζ) A U) (v : Detect z (point p ζ) A V) : False := by
  obtain ⟨j,u,hu⟩ := u
  obtain ⟨l,v,hv⟩ := v
  have hn : jet 0 (Probe z A)≠0 := by
    rw [Probe,trim_base]
    exact base_trim_ne (by rw [profile_card,flat_card ha]; omega)
  obtain ⟨r,hr⟩ := first_divides (A:=Probe z A) (trim_product z eq) hn u v
  have e := congrArg (aeval (point p ζ)) hr
  rw [_root_.map_mul,_root_.map_mul,at_base ha hm hp hz,zero_mul] at e
  exact mul_ne_zero hu hv e

theorem same_factors (ha : Flat A m p) (hu : Flat U m p) (hv : Flat V m p)
    (hm : 2≤m) (hp : 0<p) (eq : G labels A * G labels B = G labels U * G labels V) :
    (G labels A=G labels U ∧ G labels B=G labels V) ∨
    (G labels A=G labels V ∧ G labels B=G labels U) := by
  have hn := G_nonzero (A:=A) (by rw [flat_card ha]; omega)
  by_cases u : G labels A=G labels U
  · rw [←u] at eq
    exact Or.inl ⟨u,mul_left_cancel₀ hn eq⟩
  by_cases v : G labels A=G labels V
  · rw [←v,mul_comm (G labels U)] at eq
    exact Or.inr ⟨v,mul_left_cancel₀ hn eq⟩
  obtain ⟨x,a,b⟩ := choose_line u v
  have hz := Complex.isPrimitiveRoot_exp m (show m≠0 by omega)
  exact False.elim (exclusive ha hm hp hz eq (detection ha hu hm hp hz a)
    (detection ha hv hm hp hz b))

end D7.Circle
