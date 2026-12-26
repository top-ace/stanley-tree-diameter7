import D7.SingleWeight

/-! # Nonvanishing of the marked contribution for a single zero child -/
noncomputable section
open DualNumber
namespace D7.Single
open Trunk D7.Zero RowRec

variable {K : Type} [Field K] {s t : Trunk.Side} {y z a : K}

lemma kind_start (y z : K) (k : Kind) :
    AtValue 0 (edgeWeight (constY y) (constY z) k) (edgeWeight y z k) :=
  ((at_literal 0 y).pow _).mul ((at_literal 0 z).pow _)

lemma ambient_terms (x y z a : K) (s : Trunk.Side) (i : Fin 3) :
    (ambient x y z a s i).fst = State.vertex x y ((1+x)*a) i * (axis x y z a i s).fst := by
  rcases State.states i with rfl|rfl|rfl <;> simp [ambient,State.vertex,varyingG]

lemma coefficient_start (hy : y≠0) (hr : RegularShares y a) (h : leaves s=0) (t : Trunk.Side) :
    AtValue 0 (∑ i, isolateCoeff (varY K) (constY y) (constY z) (constY a) s t i)
      (y*plain y a s+a*chosen y s) := by
  have w := (at_var (0:K)).mul (kind_start y z (centreType t))
  have d := (RowRec.at_one (0:K)).add w
  have b := (at_literal (0:K) y).add w
  have n := axis_at hy h (ordinary_at y z a hy hr s)
  have r := axis_at hy h (transit_zero y z a s 1)
  have q := axis_at hy h (third_at z hy hr h)
  have g := ((RowRec.at_one (0:K)).add (at_var 0)).mul (at_literal 0 a)
  have k₀ := ((at_literal 0 y).mul n).mul (((RowRec.at_one _).mul (RowRec.at_one _)).div d (by simp))
  have k₁ := ((at_var _).mul r).mul (((at_literal 0 y).mul (RowRec.at_one _)).div d (by simp))
  have k₂ := (g.mul q).mul (((RowRec.at_one _).mul (at_literal 0 y)).div b (by simp [hy]))
  simpa [Fin.sum_univ_three,isolateCoeff,ambient_terms,ground,parentBase,State.vertex,hy]
    using (k₀.add k₁).add k₂

lemma mass_gap (x y z a : K) (reg : TransRegular x y z) (hn : y≠1)
    (hg : (1+x)*a≠0) (h : (zeroRows t).card=1) :
    (zeroMass x y z a t 1).fst-y*(zeroMass x y z a t 0).fst≠0 := by
  obtain ⟨c,hc⟩ := Multiset.card_eq_one.mp h
  have hs : (State.starProd (pin x) (pin y) (pin z) c).fst≠0 := by
    have he : State.starProd (pin x) (pin y) (pin z) c=pin (State.starProd x y z c) := by
      simp [State.starProd,map_multiset_prod]
    rw [he,pin_fst]
    apply Multiset.prod_ne_zero
    intro f
    obtain ⟨i,_,eq⟩ := Multiset.mem_map.mp f
    exact (show y+x*z^i≠0 by simpa [edgeWeight] using reg.shifted (0,i)) eq
  have ne := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hn.symm) hg) hs
  convert ne using 2
  simp only [zeroMass,hc,Multiset.map_singleton,Multiset.prod_singleton,zeroTransit]
  simp [State.transfer,varyingV,varyingG]
  ring

end D7.Single
