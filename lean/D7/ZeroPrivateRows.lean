import D7.ZeroPrivateHead

/-!
# Recovering the marked head and the unmarked row multiset

The zero centre contributes one private row even though it has no
zero neighbour. The unknown-head theorem applies as soon as the
positive centre also has a zero child. With just one zero vertex the
positive centre and the private neighbours occur together instead.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

structure Quiet (s t u v : Trunk.Side) : Prop extends Single.One s t u v where
  empty : zeroRows s=0
  empty' : zeroRows u=0

variable {s t u v : Trunk.Side}

lemma quiet_from (e : Single.One s t u v) (hs : zeroRows s=0) : Quiet s t u v := by
  have n : nu s t=0 := (nu_zero s t).mpr
    ⟨.inr e.lit,fun _ => by simp [widths,hs],fun h => (e.lit h).elim⟩
  have hw := ((nu_zero u v).mp (e.trees.nu_eq.symm.trans n)).2.1 e.bare'
  exact ⟨e,hs,State.width_empty hw⟩

lemma Quiet.left (m : Quiet s t u v) : Seat.Isolated s := ⟨m.bare,m.empty⟩
lemma Quiet.symm (m : Quiet s t u v) : Quiet u v s t := ⟨m.toOne.symm,m.empty',m.empty⟩

lemma Quiet.widths (m : Quiet s t u v) :
    degree s ::ₘ Trunk.widths t = degree u ::ₘ Trunk.widths v := by
  have h := m.trees.weights
  rw [config_pool,config_pool] at h
  simpa [zside,zhead,m.bare,m.bare',m.lit,m.lit',Trunk.widths,m.empty,m.empty',
    Multiset.singleton_add] using h

lemma Quiet.counts (m : Quiet s t u v) :
    (zeroRows t).card=(zeroRows v).card := by
  have h := congrArg Multiset.card m.widths
  simpa only [Multiset.card_cons,Nat.succ.injEq,zero_widths] using h

lemma Quiet.full_eq (m : Quiet s t u v) (x : ℕ → RowRec.Poly) :
    RowRec.F (leaves t) x (jointRows s t) = RowRec.F (leaves v) x (jointRows u v) := by
  have h : Hub.bareCount s t=Hub.bareCount u v := by
    simp [Hub.bareCount,Hub.nullity,m.bare,m.bare',m.lit,m.lit']
  obtain ⟨p,hp,he⟩ := private_order x m.left m.lit
  obtain ⟨q,hq,hk⟩ := private_order x m.symm.left m.lit'
  have e := Hub.ordered_eq x m.trees h
  rw [hp,hq] at e
  have k := congrArg Hub.dropScale (mul_left_cancel₀ Polynomial.X_ne_zero e)
  rw [he,hk,Hub.mass_invariant _ m.trees] at k
  have hn := Hub.mass_ne (Hub.ladder x) (Hub.nonzero_ladder x)
  exact mul_left_cancel₀ (mul_ne_zero (hn u) (hn v)) k

lemma private_size (s : Trunk.Side) (h : leaves s=0) : (privateList s).card = degree s := by
  rw [privateList,Multiset.card_map,Pure.card_full h]

lemma private_parts (s : Trunk.Side) (h : leaves s=0) :
    privateList s = direct s + (positive s).map Prod.fst + Multiset.replicate (zeroRows s).card 0 := by
  conv => lhs; rw [privateList,←Pure.active_full h,←split_active s,Multiset.map_add]
  have k : ((children s).map label) = (childData s).map Prod.fst := by
    rw [childData,Multiset.map_map];rfl
  rw [k,←split_children,Multiset.map_add,Multiset.map_map]
  simp [direct,Multiset.map_const',add_comm,add_left_comm]

lemma private_split (a : Seat.Isolated s) :
    privateList s = direct s + (positive s).map Prod.fst := by
  simp [private_parts s a.1,a.2]

lemma Quiet.read (m : Quiet s t u v) (h : zeroRows t ≠ 0) :
    leaves t=leaves v ∧ jointRows s t=jointRows u v := by
  apply RowRec.unknown_head _ _ m.full_eq
  · rw [jointRows,Multiset.card_cons]
    have := Multiset.card_pos.mpr h
    omega
  intro c hc
  rw [jointRows,Multiset.mem_cons] at hc
  rcases hc with rfl|hc
  · rw [private_size s m.bare]
    exact centre_positive m.trees.left
  exact zero_row_positive hc

end D7.Zero
