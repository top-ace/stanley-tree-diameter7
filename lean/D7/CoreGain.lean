import D7.CoreLeading

/-! # Nonzero leading terms for a nonisolated side and its neighbour -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Pole Machine Deck

lemma y_ne (i : ℕ) : y i≠0 := left_ne_zero_of_mul_eq_one (yb i)

lemma ask_zero (p : Dual) : ask 0 p=Hub.psi model.y p := by simp [ask]

lemma lit_ask {t : Side} (h : leaves t≠0) (d : ℕ) :
    ask d (start t)= C (b (leaves t)) * ask (leaves t+d) (H (zeroRows t)) := by
  rw [start_eq,Hub.rate,ite_eq_right h,ask,ask,←Hub.scalar,pow_add]
  apply congrArg (Hub.psi model.y)
  change X^d * (C (C (b (leaves t))) * X ^ leaves t * H (zeroRows t))=_
  ring

lemma lit_head {t : Side} (h : leaves t≠0) :
    Head (G t) (zeroRows t).card (weight (zeroRows t)) := by
  rw [G,←ask_zero,lit_ask h,add_zero]
  have q := (ask_head (zeroRows t) (leaves t) (Nat.pos_of_ne_zero h)).scale (b (leaves t))
  rwa [mul_left_comm,mul_comm (b (leaves t)),yb,mul_one] at q

lemma bare_head {t : Side} (h : leaves t=0) (n : zeroRows t≠0) :
    ∃ a : ℕ, 0<a ∧ Head (G t) ((zeroRows t).card-1) (a*y 1) := by
  rw [G,start_zero h,←ask_zero]
  exact zero_head (positive t) n

lemma G_ne {s : Side} (h : Ready s) : G s≠0 := by
  let _ := Pole.char0
  intro z
  by_cases b : leaves s=0
  · obtain ⟨a,p,_,c⟩ := bare_head b (h.resolve_left (not_not.mpr b))
    rw [z,coeff_zero] at c
    exact mul_ne_zero (Nat.cast_ne_zero.mpr p.ne') (y_ne _) c.symm
  have y := (lit_head b).2
  rw [z,coeff_zero] at y
  exact Nat.cast_ne_zero.mpr (weight_pos (positive s)).ne' y.symm

def gain (s t : Side) := form (RowRec.buds s)*G t+E t

lemma isolated_many {s : Side} (h : Isolated s) (hs : Alive s) :
    0<(RowRec.buds s).card := by
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero hs
  have u : label a≠0 := by
    intro e
    have k : row a∈zeroRows s :=
      Multiset.mem_map.mpr ⟨a,Multiset.mem_filter.mpr ⟨ha,e⟩,rfl⟩
    rw [h.2] at k
    exact Multiset.notMem_zero _ k
  rw [RowRec.buds,Multiset.card_map]
  apply Multiset.card_pos.mpr
  intro e
  have k : tag a∈bright s :=
    Multiset.mem_map.mpr ⟨a,Multiset.mem_filter.mpr ⟨(Multiset.mem_filter.mp ha).1,u⟩,rfl⟩
  rw [e] at k
  exact Multiset.notMem_zero _ k

lemma gain_head {s t : Side} (m : 0<(RowRec.buds s).card) (h : Ready t) :
    ∃ d a, a≠0 ∧ Head (gain s t) (d+1) a ∧ (G t).natDegree≤d := by
  let _ := Pole.char0
  have f := form_head (RowRec.buds s)
  have p := weight_pos (positive t)
  by_cases b0 : leaves t=0
  · have ne := h.resolve_left (not_not.mpr b0)
    obtain ⟨a,u,g⟩ := bare_head b0 ne
    have e := ask_head (zeroRows t) 1 (by decide)
    have n := Multiset.card_pos.mpr ne
    have step : (zeroRows t).card-1+1=(zeroRows t).card := by omega
    refine ⟨(zeroRows t).card-1,↑(RowRec.buds s).card*(a*y 1)+weight (zeroRows t)*y 1,?_,?_,g.1⟩
    · rw [←mul_assoc,←add_mul,←Nat.cast_mul,←Nat.cast_add]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (y_ne _)
    rw [gain,E,start_zero b0,step]
    have v := f.mul g
    rw [add_comm 1,step] at v
    exact v.add e
  have g := lit_head b0
  have e := ((ask_head (zeroRows t) (leaves t+1) (by omega)).scale (b (leaves t))).next
  refine ⟨(zeroRows t).card,↑(RowRec.buds s).card*weight (zeroRows t),
    mul_ne_zero (Nat.cast_ne_zero.mpr m.ne') (Nat.cast_ne_zero.mpr p.ne'),?_,g.1⟩
  rw [gain,E,lit_ask b0]
  have z := f.mul g
  rw [add_comm 1] at z
  simpa only [add_zero] using z.add e

end D7.Seat
