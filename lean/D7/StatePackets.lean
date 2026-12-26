import D7.StateBinPrime

/-!
# Recovering all positive (effective degree, terminal row) pairs

A vanishing product is exactly the case of a bare effective centre.
Consequently the regular case needs positivity assumptions only on
the first tree.
-/

noncomputable section
namespace D7.State
open D7.Trunk

lemma prime_packet {f : Bi} (hf : Prime f) {s : Multiset Tag} (h : f ∣ bivariate s) :
    ∃ p ∈ s, f ∣ binomial p := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [bivariate,Multiset.map_zero,Multiset.prod_zero] at h
    exact (hf.not_dvd_one h).elim
  | cons p s ih =>
    rw [bivariate,Multiset.map_cons,Multiset.prod_cons,←bivariate] at h
    rcases hf.dvd_or_dvd h with hp|hs
    · exact ⟨p,Multiset.mem_cons_self _ _,hp⟩
    obtain ⟨q,hq,hd⟩ := ih hs
    exact ⟨q,Multiset.mem_cons_of_mem hq,hd⟩

lemma packet_max {s t : Multiset Tag} (hs : ∀ p ∈ s, 0 < p.1) (ht : ∀ q ∈ t, 0 < q.1)
    (h : bivariate s = bivariate t) {p : Tag} (hp : p ∈ s)
    (hle : ∀ q ∈ t, q.1 ≤ p.1) : p ∈ t := by
  have hn := hs p hp
  let : NeZero p.1 := ⟨hn.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Closure p.1
  obtain ⟨f,hf,hd,he⟩ := point_prime ζ (binomial_nonzero hn)
    ((binomial_root p ζ).mpr hζ.pow_eq_one)
  have hh : f ∣ bivariate s :=
    hd.trans (Multiset.dvd_prod (Multiset.mem_map.mpr ⟨p,hp,rfl⟩))
  rw [h] at hh
  obtain ⟨q,hq,hq'⟩ := prime_packet hf hh
  rw [binomial_match hn (ht q hq) (hle q hq) hζ he hd hq']
  exact hq

theorem bivariate_injective {s t : Multiset Tag}
    (hs : ∀ p ∈ s, 0 < p.1) (ht : ∀ q ∈ t, 0 < q.1)
    (h : bivariate s = bivariate t) : s = t := by
  induction s using Multiset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases hn : s+t = 0
    · have hc := congrArg Multiset.card hn
      rw [Multiset.card_add,Multiset.card_zero] at hc
      rw [Multiset.card_eq_zero.mp (show s.card = 0 by omega),
        Multiset.card_eq_zero.mp (show t.card = 0 by omega)]
    obtain ⟨p,hp,hle⟩ := Multiset.exists_max_image Prod.fst hn
    have both : p ∈ s ∧ p ∈ t := by
      rcases Multiset.mem_add.mp hp with hp|hp
      · exact ⟨hp,packet_max hs ht h hp (fun q hq => hle q (Multiset.mem_add.mpr (.inr hq)))⟩
      exact ⟨packet_max ht hs h.symm hp (fun q hq => hle q (Multiset.mem_add.mpr (.inl hq))),hp⟩
    have hne := binomial_nonzero (hs p both.1)
    obtain ⟨s',rfl⟩ := Multiset.exists_cons_of_mem both.1
    obtain ⟨t',rfl⟩ := Multiset.exists_cons_of_mem both.2
    simp only [bivariate,Multiset.map_cons,Multiset.prod_cons] at h
    exact congrArg (p ::ₘ ·) (ih s' (Multiset.lt_cons_self _ _)
      (fun i hi => hs i (Multiset.mem_cons_of_mem hi))
      (fun i hi => ht i (Multiset.mem_cons_of_mem hi)) (mul_left_cancel₀ hne h))

variable {s t u w : Side}

lemma packet_nonzero (s : Side) : bivariate (packet s) ≠ 0 ↔ 0 < effective s := by
  constructor
  · intro h
    apply Nat.pos_of_ne_zero
    intro he
    have e : binomial (effective s,direct s) = 0 := by
      simp [binomial,he,(bare_parts he).1,residue,terminalPolynomial]
    apply h
    rw [bivariate,packet,Multiset.map_cons,Multiset.prod_cons,e,zero_mul]
  intro h
  apply Multiset.prod_ne_zero
  intro he
  obtain ⟨p,hp,hz⟩ := Multiset.mem_map.mp he
  exact binomial_nonzero (packet_pos h _ hp) hz

theorem effective_iff (m : Match s t u w) (h : bothLit s t) :
    (0 < effective s ∧ 0 < effective t) ↔ (0 < effective u ∧ 0 < effective w) := by
  have e := bivariate_eq m h
  have k (p q : Multiset Tag) : bivariate (p+q) = bivariate p * bivariate q := by
    simp [bivariate]
  rw [k,k] at e
  rw [←packet_nonzero,←packet_nonzero,←packet_nonzero,←packet_nonzero,←mul_ne_zero_iff,
    ←mul_ne_zero_iff,e]

theorem positive_packets (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t) :
    packet s + packet t = packet u + packet w := by
  obtain ⟨hu,hw⟩ := (effective_iff m h).mp ⟨hs,ht⟩
  exact bivariate_injective
    (fun p hp => (Multiset.mem_add.mp hp).elim (packet_pos hs p) (packet_pos ht p))
    (fun p hp => (Multiset.mem_add.mp hp).elim (packet_pos hu p) (packet_pos hw p))
    (bivariate_eq m h)

end D7.State

