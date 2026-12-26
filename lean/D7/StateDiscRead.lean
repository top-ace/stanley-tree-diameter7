import D7.StateDiscPrime

/-!
# Reading the positive rows on the active side

The primitive-root test separates the largest remaining width.
After cancellation the centre multiplier itself is known, including
the singleton correction of the bare centre.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {s t u w : Side} {c d : Row} {A B : Multiset Row}

lemma prime_disc {f : Bi} (h : Prime f) (e : f ∣ discs A) :
    ∃ c ∈ A, f ∣ disc c := by
  induction A using Multiset.induction_on with
  | empty => exact (h.not_dvd_one (by simpa [discs] using e)).elim
  | cons c l ih =>
    rw [discs,Multiset.map_cons,Multiset.prod_cons,←discs] at e
    rcases h.dvd_or_dvd e with g|g
    · exact ⟨c,Multiset.mem_cons_self _ _,g⟩
    obtain ⟨d,hd,hk⟩ := ih g
    exact ⟨d,Multiset.mem_cons_of_mem hd,hk⟩

lemma disc_match {f : Bi} {ζ : Closure} (a : validRow c) (b : validRow d)
    (le : d.card≤c.card) (hp : IsPrimitiveRoot ζ c.card)
    (he : lensPoint ζ f=0) (hd : f ∣ disc c) (hk : f ∣ disc d) : c=d := by
  have h : lensPoint ζ (disc d)=0 := by
    obtain ⟨q,hq⟩ := hk
    rw [hq,_root_.map_mul,he,zero_mul]
  have e := (le.eq_or_lt.resolve_right fun l =>
    hp.pow_ne_one_of_pos_of_lt b.1.ne' l ((disc_point d ζ).mp h)).symm
  apply lens_same e
  have k := dvd_sub hd hk
  rw [disc,disc,e,sub_sub_sub_cancel_right,←map_sub] at k
  by_contra n
  have g := natDegree_le_of_dvd k (C_ne_zero.mpr (sub_ne_zero.mpr n))
  rw [natDegree_C] at g
  exact (disc_divisor a.1 he hd).not_ge g

lemma disc_max (a : ∀ c ∈ A, validRow c) (b : ∀ d ∈ B, validRow d)
    (e : discs A*lockTerm s = discs B*lockTerm u) (hc : c ∈ A)
    (le : ∀ d ∈ B, d.card≤c.card) : c ∈ B := by
  have hv := a c hc
  let : NeZero c.card := ⟨hv.1.ne'⟩
  obtain ⟨ζ,hp⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Closure c.card
  obtain ⟨f,hf,hd,he⟩ := lens_prime ζ (disc_nonzero c hv.1)
    ((disc_point c ζ).mpr hp.pow_eq_one)
  have m : f ∣ discs B*lockTerm u := by
    rw [←e]
    exact (hd.trans (Multiset.dvd_prod (show disc c ∈ A.map disc from
      Multiset.mem_map.mpr ⟨c,hc,rfl⟩))).trans (dvd_mul_right _ _)
  have p := (hf.dvd_or_dvd m).resolve_right (disc_prime_lock hv hp hf hd he _)
  obtain ⟨d,hg,hh⟩ := prime_disc hf p
  rw [disc_match hv (b d hg) (le d hg) hp he hd hh]
  exact hg

theorem discs_compare (a : ∀ c ∈ A, validRow c) (b : ∀ d ∈ B, validRow d)
    (e : discs A*lockTerm s = discs B*lockTerm u) : A=B ∧ lockTerm s=lockTerm u := by
  induction A using Multiset.strongInductionOn generalizing B with
  | _ A ih =>
    by_cases h : A+B=0
    · obtain ⟨ha,hb⟩ : A=0 ∧ B=0 := by simpa using h
      exact ⟨ha.trans hb.symm,by simpa [ha,hb,discs] using e⟩
    obtain ⟨c,hc,hm⟩ := Multiset.exists_max_image Multiset.card h
    have hh : c ∈ A ∧ c ∈ B := by
      rcases Multiset.mem_add.mp hc with ha|hb
      · exact ⟨ha,disc_max a b e ha fun j hj => hm j (Multiset.mem_add.mpr (.inr hj))⟩
      exact ⟨disc_max b a e.symm hb fun j hj => hm j (Multiset.mem_add.mpr (.inl hj)),hb⟩
    have hn := disc_nonzero c (a c hh.1).1
    obtain ⟨A',rfl⟩ := Multiset.exists_cons_of_mem hh.1
    obtain ⟨B',rfl⟩ := Multiset.exists_cons_of_mem hh.2
    simp only [discs,Multiset.map_cons,Multiset.prod_cons,mul_assoc] at e
    obtain ⟨i,j⟩ := ih A' (Multiset.lt_cons_self _ _)
      (fun _ hj => a _ (Multiset.mem_cons_of_mem hj))
      (fun _ hj => b _ (Multiset.mem_cons_of_mem hj)) (mul_left_cancel₀ hn e)
    exact ⟨congrArg (c ::ₘ ·) i,j⟩

lemma valid_unpadded (t : Side) : ∀ c ∈ unpadded t, validRow c := by
  intro c hc
  obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hc
  exact valid_positive hj

theorem Singular.many (m : Singular s t u w) (n : 2 ≤ (positive t).card) :
    unpadded t=unpadded w ∧ lockTerm s=lockTerm u :=
  discs_compare (valid_unpadded _) (valid_unpadded _) (m.many_eq n)

end D7.State
