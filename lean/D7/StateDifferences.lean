import D7.StateDirection

/-!
# Recovering the monic differences, with repetitions

The prime selected at a maximal degree divides one factor on the
other side. Subtracting the two polynomials makes the degree drop.
The same prime rules out any nonconstant remainder.
-/

noncomputable section
namespace D7.State
open Polynomial

def centered (p : Uni) : Prop := p.Monic ∧ p.coeff 0 = 0 ∧ 0 < p.natDegree

def differences (s : Multiset Uni) : Bi := (s.map delta).prod

lemma prime_hits {f : Bi} (hf : Prime f) {s : Multiset Uni} (h : f ∣ differences s) :
    ∃ p ∈ s, f ∣ delta p := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [differences,Multiset.map_zero,Multiset.prod_zero] at h
    exact (hf.not_dvd_one h).elim
  | cons p s ih =>
    rw [differences,Multiset.map_cons,Multiset.prod_cons,←differences] at h
    rcases hf.dvd_or_dvd h with hp|hs
    · exact ⟨p,Multiset.mem_cons_self _ _,hp⟩
    obtain ⟨q,hq,hd⟩ := ih hs
    exact ⟨q,Multiset.mem_cons_of_mem hq,hd⟩

lemma same_direction {p q : Uni} (hp : centered p) (hq : centered q)
    (hle : q.natDegree ≤ p.natDegree) {ζ : Closure} (hζ : IsPrimitiveRoot ζ p.natDegree)
    {f : Bi} (hf : direction ζ f.leadingCoeff = 0) (hd : f ∣ delta p)
    (he : f ∣ delta q) : p = q := by
  have same : q.natDegree = p.natDegree := hle.eq_or_lt.resolve_right fun hlt =>
    hζ.pow_ne_one_of_pos_of_lt hq.2.2.ne' hlt
      ((direction_iff hq.2.2 ζ).mp (direction_dvd hf he))
  by_contra hn
  have hne := sub_ne_zero.mpr hn
  have hdeg : p.degree = q.degree := by
    rw [degree_eq_natDegree hp.1.ne_zero,degree_eq_natDegree hq.1.ne_zero,same]
  have hl : (p-q).natDegree < p.natDegree :=
    natDegree_lt_natDegree hne (degree_sub_lt_left hdeg hp.1.ne_zero
      (hp.1.leadingCoeff.trans hq.1.leadingCoeff.symm))
  have hpos : 0 < (p-q).natDegree := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hh := eq_C_of_natDegree_eq_zero hz
    rw [coeff_sub,hp.2.1,hq.2.1,sub_self,map_zero] at hh
    exact hne hh
  have ht : f ∣ delta (p-q) := by rw [delta_sub]; exact dvd_sub hd he
  exact hζ.pow_ne_one_of_pos_of_lt hpos.ne' hl
    ((direction_iff hpos ζ).mp (direction_dvd hf ht))

lemma match_max {s t : Multiset Uni} (hs : ∀ p ∈ s, centered p) (ht : ∀ q ∈ t, centered q)
    (h : Associated (differences s) (differences t))
    {p : Uni} (hp : p ∈ s) (hle : ∀ q ∈ t, q.natDegree ≤ p.natDegree) : p ∈ t := by
  obtain ⟨ζ,f,hζ,hf,hd,he⟩ := prime_direction (hs p hp).2.2
  have hh : f ∣ differences s :=
    hd.trans (Multiset.dvd_prod (Multiset.mem_map.mpr ⟨p,hp,rfl⟩))
  obtain ⟨q,hq,hd'⟩ := prime_hits hf (h.dvd_iff_dvd_right.mp hh)
  rw [same_direction (hs p hp) (ht q hq) (hle q hq) hζ he hd hd']
  exact hq

theorem differences_determine {s t : Multiset Uni}
    (hs : ∀ p ∈ s, centered p) (ht : ∀ q ∈ t, centered q)
    (h : Associated (differences s) (differences t)) : s = t := by
  induction s using Multiset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases hn : s+t = 0
    · have hc := congrArg Multiset.card hn
      rw [Multiset.card_add,Multiset.card_zero] at hc
      rw [Multiset.card_eq_zero.mp (show s.card = 0 by omega),
        Multiset.card_eq_zero.mp (show t.card = 0 by omega)]
    obtain ⟨p,hp,hle⟩ := Multiset.exists_max_image Polynomial.natDegree hn
    have both : p ∈ s ∧ p ∈ t := by
      rcases Multiset.mem_add.mp hp with hp|hp
      · exact ⟨hp,match_max hs ht h hp (fun q hq => hle q (Multiset.mem_add.mpr (.inr hq)))⟩
      exact ⟨match_max ht hs h.symm hp (fun q hq => hle q (Multiset.mem_add.mpr (.inl hq))),hp⟩
    have hne := delta_nonzero (hs p both.1).2.2
    obtain ⟨s',rfl⟩ := Multiset.exists_cons_of_mem both.1
    obtain ⟨t',rfl⟩ := Multiset.exists_cons_of_mem both.2
    simp only [differences,Multiset.map_cons,Multiset.prod_cons] at h
    exact congrArg (p ::ₘ ·) (ih s' (Multiset.lt_cons_self _ _)
      (fun i hi => hs i (Multiset.mem_cons_of_mem hi))
      (fun i hi => ht i (Multiset.mem_cons_of_mem hi))
      (h.of_mul_left (Associated.refl _) hne))

lemma N_centered {c : RowRec.Row} (hc : 0 < c.card) : centered (RowRec.N c) := by
  have h : 0 < (RowRec.monicRow c).natDegree := by rw [RowRec.monicRow_degree]; exact hc
  refine ⟨(RowRec.monicRow_monic c).sub_of_left
    (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp h)),?_,?_⟩
  · simp [RowRec.N]
  rw [RowRec.N,natDegree_sub_C]
  exact h

theorem rows_of_differences {s t : Multiset RowRec.Row}
    (hs : ∀ p ∈ s, 0 < p.card) (ht : ∀ q ∈ t, 0 < q.card)
    (h : Associated (differences (s.map RowRec.N)) (differences (t.map RowRec.N))) :
    s.map RowRec.N = t.map RowRec.N := by
  refine differences_determine ?_ ?_ h
  · intro p hp
    obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hp
    exact N_centered (hs c hc)
  intro p hp
  obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hp
  exact N_centered (ht c hc)

end D7.State

