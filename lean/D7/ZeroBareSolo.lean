import D7.ZeroBareFinish

/-!
# A single positive child on the distinguished leaf

The location is forced by the depth of that half. The type of the
child, the number of zero children, and the direct count at the star
centre are already known before the distinguished weight is known.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

structure StarSolo (s t u v : Trunk.Side) (j k : Tag) : Prop extends BareStar s t u v where
  none : positive s=0
  none' : positive u=0
  child : positive t={j}
  child' : positive v={k}
  types : childType j=childType k

variable {s t u v : Trunk.Side} {j k : Tag}

lemma BareStar.solo (m : BareStar s t u v) (h : countBright s t=1) :
    ∃ j k, StarSolo s t u v j k := by
  have a := (solo_cases h).resolve_left (fun z => m.opp.1 z.other)
  have b := (solo_cases (m.count.symm.trans h)).resolve_left (fun z => m.opp.2 z.other)
  obtain ⟨j,hj⟩ := Multiset.card_eq_one.mp a.one
  obtain ⟨k,hk⟩ := Multiset.card_eq_one.mp b.one
  have eq := m.roots
  rw [a.other,b.other,zero_add,zero_add,hj,hk,Multiset.map_singleton,Multiset.map_singleton] at eq
  exact ⟨j,k,m,a.other,b.other,hj,hk,Multiset.singleton_inj.mp eq⟩

lemma StarSolo.swap (m : StarSolo s t u v j k) : StarSolo u v s t k j :=
  ⟨⟨m.symm,m.long',m.short',m.long,m.short,m.head.symm,m.spokes.symm⟩,
    m.none',m.none,m.child',m.child,m.types.symm⟩

lemma StarSolo.lone (m : StarSolo s t u v j k) : Solo t s :=
  ⟨by rw [m.child,Multiset.card_singleton],m.none⟩

lemma StarSolo.darks (m : StarSolo s t u v j k) :
    (zeroRows s).card=(zeroRows u).card := by
  simpa only [zero_widths] using m.counts

lemma StarSolo.direct_count (m : StarSolo s t u v j k) :
    (Trunk.direct s).card=(Trunk.direct u).card := m.passive_direct m.none m.none'

lemma StarSolo.sizes (m : StarSolo s t u v j k) : j.2.card=k.2.card := congrArg Prod.fst m.types
lemma StarSolo.roots_eq (m : StarSolo s t u v j k) : j.1=k.1 := congrArg Prod.snd m.types

lemma StarSolo.size (m : StarSolo s t u v j k) : 0 < j.2.card :=
  State.positive_size (s:=t) (by rw [m.child];simp)

lemma StarSolo.child_known (m : StarSolo s t u v j k) (ha : Trunk.direct t=0)
    (hb : Trunk.direct v=0) : j=k := by
  have h : degree t=degree v := by
    rw [direct_total,direct_total,m.short,m.short',m.child,m.child',Multiset.card_singleton,
      Multiset.card_singleton,ha,hb]
  have e := m.align_of_weight h
  have ff : Aligned t s v u :=
    ⟨e.left.symm,e.right.symm,e.headB,e.headA,e.sizesB,e.sizesA⟩
  have h' := m.lone.equal m.swap.lone m.flip.compare ff
  rw [m.child,m.child'] at h'
  exact Multiset.singleton_inj.mp h'

lemma StarSolo.high_value (m : StarSolo s t u v j k) (x z a : ℚ) (ha : (z-1)*a=1+x) :
    x^2 * testMass x z a t s + rarePart x z a t s =
    x^2 * testMass x z a v u + rarePart x z a v u := by
  rw [←rare_limit _ _ _ m.lone m.first.symm,←rare_limit _ _ _ m.swap.lone m.second.symm]
  exact m.flip.high (by rw [m.lone.count];omega) x z a ha

end D7.Zero
