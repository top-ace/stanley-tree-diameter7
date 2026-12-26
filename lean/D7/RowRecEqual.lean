import D7.RowRecPairReverse
import D7.RowRecTriple

/-!
# Identical nonconstant profiles with a repeated size

A single equation in the formal coordinates, together with the unordered
pair at each singleton size, determines the two sides up to interchange.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {A B U V : Side}

lemma G_nonzero (h : 0<A.card) : G labels A≠0 := by
  intro hz
  let z : ℕ → ℚ := fun _ => 0
  have hg : G (direction z) A=0 := by rw [←labels_G,hz,Polynomial.map_zero]
  have h₀ := trim_base z A
  rw [trim_G,hg,zero_comp,jet_zero] at h₀
  exact base_trim_ne (L:=profile A) (by rw [profile_card]; exact h) h₀.symm

lemma mixed_of_profile (non : nonconstant A) (rep : ∃ p, 1<(profile A).count p) :
    Mixed (profile A) :=
  ⟨fun p => by rw [profile_card]; exact group_lt non p,rep⟩

lemma nonconstant_of_mixed (mix : Mixed (profile A)) : nonconstant A := by
  obtain ⟨p,hp⟩ := mix.2
  have hm := Multiset.count_pos.mp (show 0<(profile A).count p by omega)
  have h := (mix.1 p).ne
  rw [ne_eq,Multiset.count_eq_card] at h
  push Not at h
  exact ⟨p,hm,h⟩

theorem no_obstruction {L : Multiset ℕ} {j l : ℕ} {f g c : ℕ → ℚ} {T : Poly}
    (e : Obstruction L j l f g c T) : False := by
  rcases e.shape with hp|ht
  · exact e.not_pair hp
  · have equal : j=2 ∧ l=2 := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hj,hl⟩ := ht
      exact ⟨hj,hl⟩
    obtain ⟨rfl,rfl⟩ := equal
    exact e.not_triple ht

lemma EqualData.remaining (e : EqualData A B U V) (h : A=U) : B=V := by
  have mix : Mixed (profile B) := e.equalB ▸ e.mixed
  apply formal_repeated (e.equalB.symm.trans e.equalV) (nonconstant_of_mixed mix) mix.2
  have hG := e.productEq
  rw [←h] at hG
  exact mul_left_cancel₀ (G_nonzero (by rw [←profile_card]; exact e.mixed.pos)) hG

theorem EqualData.recover (e : EqualData A B U V) :
    (A=U ∧ B=V) ∨ (A=V ∧ B=U) := by
  by_cases hu : A=U
  · exact Or.inl ⟨hu,e.remaining hu⟩
  by_cases hv : A=V
  · exact Or.inr ⟨hv,e.swap.remaining hv⟩
  obtain ⟨_,_,_,_,_,_,bad⟩ := obstruction_exists e hu hv
  exact False.elim (no_obstruction bad)

/-- Same size profile on all four sides. Only the rows at sizes occurring
exactly once on each side are known across the two sides. -/
theorem equal_profiles (hB : profile A=profile B) (hU : profile A=profile U)
    (hV : profile A=profile V) (pos : ∀ p ∈ profile A, 0<p)
    (non : nonconstant A) (rep : ∃ p, 1<(profile A).count p)
    (singleton : ∀ p, (profile A).count p=1 → group (A+B) p=group (U+V) p)
    (eq : G labels A*G labels B=G labels U*G labels V) :
    (A=U ∧ B=V) ∨ (A=V ∧ B=U) :=
  EqualData.recover ⟨hB,hU,hV,pos,mixed_of_profile non rep,singleton,eq⟩

end D7.RowRec
