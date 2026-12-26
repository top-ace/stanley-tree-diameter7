import D7.StateSpan

/-!
# Orienting a singular pair

If a centre has effective degree zero it has neither positive children
nor direct terminals. The candidate can also be oriented this way.
When both centres have zero children, the centre types and hence the
positive child types are already known.
-/

noncomputable section
namespace D7.State
open D7.Trunk
open RowRec (N form curve)

structure Singular (s t u w : Side) : Prop where
  compare : Match s t u w
  lit : bothLit s t
  ds : zeroRows s ≠ 0
  dt : zeroRows t ≠ 0
  es : effective s = 0
  eu : effective u = 0

variable {s t u w : Side}

lemma singular_choice (m : Match s t u w) (h : bothLit s t) (es : effective s=0)
    (dt : zeroRows t ≠ 0) : Singular s t u w ∨ Singular s t w u := by
  have ds : zeroRows s ≠ 0 := fun e => active_free m.left e (bare_parts es).2
  by_cases e : effective u=0
  · exact .inl ⟨m,h,ds,dt,es,e⟩
  right
  refine ⟨Zero.exchange_right m,h,ds,dt,es,Nat.eq_zero_of_not_pos (fun g => ?_)⟩
  exact es.symm.not_lt ((effective_iff m h).mpr ⟨Nat.pos_of_ne_zero e,g⟩).1

lemma Singular.right_lit (m : Singular s t u w) : bothLit u w :=
  (recognize m.compare).mp m.lit

lemma Singular.inverse (m : Singular s t u w) : Singular u w s t := by
  obtain ⟨a,b⟩ := affected_iff m.compare m.lit m.ds m.dt
  exact ⟨m.compare.symm,m.right_lit,a,b,m.eu,m.es⟩

lemma Singular.heads (m : Singular s t u w) : centres s t = centres u w :=
  affected_centres m.compare m.lit m.ds m.dt

lemma Singular.children (m : Singular s t u w) :
    (positive t).map childType = (positive w).map childType := by
  simpa only [(bare_parts m.es).2,(bare_parts m.eu).2,zero_add] using
    m.compare.positive_types m.heads

lemma Singular.rate (m : Singular s t u w) : effective t=effective w := by
  have e := congrArg (fun l => (l.map Prod.fst).sum) m.heads
  have g : Trunk.degree s+Trunk.degree t = Trunk.degree u+Trunk.degree w := by
    simpa [centres,centreType,Trunk.degree] using e
  have d := congrArg Multiset.card (packet_weights m.compare m.lit)
  rw [Multiset.card_add,Multiset.card_add] at d
  simp only [direct_total,(bare_parts m.es).1,(bare_parts m.es).2,
    (bare_parts m.eu).1,(bare_parts m.eu).2,Multiset.card_zero] at g
  unfold effective
  omega

lemma Singular.direct_size (m : Singular s t u w) : (direct t).card = (direct w).card := by
  have g := m.rate
  have n := congrArg Multiset.card m.children
  rw [Multiset.card_map,Multiset.card_map] at n
  unfold effective at g
  omega

lemma Singular.quiet (m : Singular s t u w) (h : positive t=0) : positive w=0 := by
  simpa only [h,Multiset.map_zero,eq_comm (a:=(0:Multiset Kind)),Multiset.map_eq_zero] using
    m.children

lemma Singular.direct_pair (m : Singular s t u w) (h : direct t=direct w) :
    directPair s t = directPair u w := by
  rw [directPair,directPair,(bare_parts m.es).1,(bare_parts m.eu).1,h]

lemma Singular.dark_monic (m : Singular s t u w)
    (h : direct t=direct w) (p : unpadded t=unpadded w) :
    (zeroRows s+zeroRows t).map N = (zeroRows u+zeroRows w).map N := by
  have k := padding_pair m.compare
  rw [m.direct_pair h,add_left_inj] at k
  have g := monic_rows m.compare
  rw [monic_part,monic_part,k,p,show unpadded s=0 by simp [unpadded,(bare_parts m.es).2],
    show unpadded u=0 by simp [unpadded,(bare_parts m.eu).2]] at g
  exact add_right_cancel g

lemma Singular.terminal_sum (m : Singular s t u w) :
    (zeroRows s).sum+(zeroRows t).sum + ((unpadded t).sum+direct t) =
    (zeroRows u).sum+(zeroRows w).sum + ((unpadded w).sum+direct w) := by
  have e := m.compare.tips
  simp only [terminals,tip_split,(bare_parts m.es).1,(bare_parts m.es).2,
    (bare_parts m.eu).1,(bare_parts m.eu).2,Multiset.map_zero,Multiset.sum_zero,
    zero_add,add_zero] at e
  unfold unpadded
  calc
    _ = (zeroRows s).sum + (direct t+((zeroRows t).sum+((positive t).map Prod.snd).sum)) := by
        ac_rfl
    _ = _ := by rw [e];ac_rfl

lemma Singular.child_sum (m : Singular s t u w) (d : direct t=direct w)
    (k : (zeroRows s).sum+(zeroRows t).sum=(zeroRows u).sum+(zeroRows w).sum) :
    (unpadded t).sum=(unpadded w).sum := by
  have e := m.terminal_sum
  rw [k,d,add_right_inj] at e
  exact add_right_cancel e

lemma Singular.finish (m : Singular s t u w) (d : zeroRows s+zeroRows t=zeroRows u+zeroRows w)
    (a : positive t=positive w) : allChildren s t=allChildren u w :=
  combine d (by rw [(bare_parts m.es).2,(bare_parts m.eu).2,a])

end D7.State
