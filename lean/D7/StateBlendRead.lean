import D7.StateBlend

/-!
# Reading the two sides of an affected pair

The leading coefficient supplies the centre label and the opposite
effective degree. Every selected-side row contributes an irreducible
factor of degree at least two. The other side contributes only linear
factors, so it cannot absorb any of those rows.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

lemma reserves_monic (l : Multiset Row) : (reserves l).Monic := by
  apply monic_multiset_prod_of_monic
  intro c _
  exact (monic_X_pow _).mul (by simpa using (monic_X_add_C (1:Uni)))

lemma crests_monic (l : Multiset Row) : (crests l).Monic :=
  monic_multiset_prod_of_monic _ _ fun _ _ => (crest_monic _).1

lemma crest_not_reserves {c : Row} (hc : validRow c) (l : Multiset Row) :
    ¬crest c ∣ reserves l := by
  have hp := (crest_irreducible hc).prime
  have hd := (crest_monic c).2
  have hs := hc.1
  induction l using Multiset.induction_on with
  | empty => simpa [reserves] using hp.not_dvd_one
  | cons b l ih =>
    rw [reserves,Multiset.map_cons,Multiset.prod_cons,←reserves]
    intro e
    have h := (hp.dvd_or_dvd e).resolve_right ih
    rcases hp.dvd_or_dvd h with h|h
    · have hl := natDegree_le_of_dvd (hp.dvd_of_dvd_pow h) X_ne_zero
      rw [natDegree_X] at hl
      omega
    have hm : (X+1:Bi).Monic := by simpa using monic_X_add_C (1:Uni)
    have hl := natDegree_le_of_dvd h hm.ne_zero
    rw [show (X+1:Bi).natDegree = 1 by simp] at hl
    omega

lemma crest_hit {c : Row} (hc : validRow c) {l : Multiset Row}
    (hl : ∀ d ∈ l, validRow d) (he : crest c ∣ crests l) : c ∈ l := by
  have hp := crest_irreducible hc
  induction l using Multiset.induction_on with
  | empty => exact (hp.prime.not_dvd_one (by simpa [crests] using he)).elim
  | cons d l ih =>
    rw [crests,Multiset.map_cons,Multiset.prod_cons,←crests] at he
    rcases hp.prime.dvd_or_dvd he with hd|ht
    · have hk := hp.associated_of_dvd (crest_irreducible (hl d (Multiset.mem_cons_self _ _))) hd
      have e := crest_injective (eq_of_monic_of_associated (crest_monic c).1 (crest_monic d).1 hk)
      exact Multiset.mem_cons.mpr (.inl e)
    exact Multiset.mem_cons_of_mem (ih (fun i hi => hl i (Multiset.mem_cons_of_mem hi)) ht)

lemma crest_compare {l k : Multiset Row} (a b : Multiset Row)
    (hl : ∀ c ∈ l, validRow c) (hk : ∀ c ∈ k, validRow c)
    (he : crests l * reserves a = crests k * reserves b) : l ≤ k := by
  induction l using Multiset.induction_on generalizing k with
  | empty => exact Multiset.zero_le _
  | cons c l ih =>
    have h := hl c (Multiset.mem_cons_self _ _)
    have p := (crest_irreducible h).prime
    have hd : crest c ∣ crests k * reserves b := by
      rw [←he,crests,Multiset.map_cons,Multiset.prod_cons,mul_assoc]
      exact dvd_mul_right _ _
    have hm := crest_hit h hk ((p.dvd_or_dvd hd).resolve_right (crest_not_reserves h _))
    obtain ⟨k',rfl⟩ := Multiset.exists_cons_of_mem hm
    simp only [crests,Multiset.map_cons,Multiset.prod_cons,mul_assoc] at he
    exact Multiset.cons_le_cons c (ih (fun i hi => hl i (Multiset.mem_cons_of_mem hi))
      (fun i hi => hk i (Multiset.mem_cons_of_mem hi)) (mul_left_cancel₀ p.ne_zero he))

lemma headScalar_nonzero (h e : ℕ) : headScalar h e ≠ 0 := by
  have hn : (1+X : Uni) ≠ 0 := by
    intro eq
    have he := congrArg (eval 0) eq
    simp at he
  exact mul_ne_zero (C_ne_zero.mpr (by positivity)) (pow_ne_zero _ hn)

lemma headScalar_equal {h e k f : ℕ} (eq : headScalar h e = headScalar k f) : h=k ∧ e=f := by
  have he := congrArg (eval 0) eq
  simp only [headScalar,eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_X,
    add_zero,one_pow,mul_one] at he
  have hh := congrArg Polynomial.natDegree eq
  simp only [headScalar,natDegree_C_mul (show (2:ℚ)^e ≠ 0 by positivity),
    natDegree_C_mul (show (2:ℚ)^f ≠ 0 by positivity),natDegree_pow] at hh
  have d : ((1+X):Uni).natDegree = 1 := by rw [add_comm]; simp
  rw [d,mul_one,mul_one] at hh
  exact ⟨hh,(pow_right_strictMono₀ (one_lt_two (α:=ℚ))).injective he⟩

variable {s t u w : Side}

theorem blend_recover (e : blend s t = blend u w) :
    Trunk.leaves s = Trunk.leaves u ∧ effective t = effective w ∧ zeroRows s = zeroRows u := by
  have he := congrArg Polynomial.leadingCoeff e
  simp only [blend,leadingCoeff_mul,leadingCoeff_C,(reserves_monic _).leadingCoeff,
    (crests_monic _).leadingCoeff,mul_one] at he
  obtain ⟨h,k⟩ := headScalar_equal he
  rw [blend,blend,he] at e
  have r := mul_left_cancel₀ (C_ne_zero.mpr (headScalar_nonzero _ _)) e
  have good (v : Side) : ∀ c ∈ zeroRows v, validRow c := fun _ h => valid_zero h
  exact ⟨h,k,le_antisymm (crest_compare _ _ (good s) (good u) r)
    (crest_compare _ _ (good u) (good s) r.symm)⟩

structure Matched (s u : Side) : Prop where
  head : Trunk.leaves s = Trunk.leaves u
  rate : effective s = effective u
  dark : zeroRows s = zeroRows u

theorem couple_match (m : Coupled s t u w) :
    Matched s u ∧ Matched t w ∨ Matched s w ∧ Matched t u := by
  rcases blend_pair m with ⟨a,b⟩|⟨a,b⟩
  · obtain ⟨hs,et,ds⟩ := blend_recover a
    obtain ⟨ht,es,dt⟩ := blend_recover b
    exact .inl ⟨⟨hs,es,ds⟩,⟨ht,et,dt⟩⟩
  obtain ⟨hs,et,ds⟩ := blend_recover a
  obtain ⟨ht,es,dt⟩ := blend_recover b
  exact .inr ⟨⟨hs,es,ds⟩,⟨ht,et,dt⟩⟩

end D7.State

