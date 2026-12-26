import D7.RowRecStarJet

/-!
# The star component and the selected positive head

The unselected contribution is an ordinary side expansion. Selection
of the lit head already costs one perturbation, so its remaining
factors need only their constant entries.
-/

noncomputable section
open DualNumber
namespace D7.RowRec
open Trunk (leaves degree widths zeroRows)
open D7.Zero (pin increment sideJet plain chosen rowWeight phi residualSum Expansion)

variable {K : Type} [Field K] (y z a : K) {s t u v : Trunk.Side}

def starPiece (x : DualNumber K) (b : K) (s t : Trunk.Side) :=
  (sideJet y z a x b s 0+x*sideJet y z a x b s 1+
    (1+x)*pin a*sideJet y z a x b s 2)*sideJet y z a x b t 0

def starWeight (s : Trunk.Side) := plain y a s+a*chosen y s

def litWeight (t : Trunk.Side) :=
  y^(D7.Zero.posStars t).card * ((widths t).map fun p => y+a*y^p).prod

def starLabels (s : Trunk.Side) :=
  starWeight y a s*rowWeight z (phi y a) s + a*chosen y s*residualSum y z a s

def starTotal (s t : Trunk.Side) :=
  starLabels y z a s*plain y a t + starWeight y a s*plain y a t*rowWeight z (phi y a) t

lemma piece_expansion (b : K) (s t : Trunk.Side) :
    Expansion b (starPiece y z a eps b s t) (starPiece y z a eps 0 s t)
      (starPiece y z a 0 1 s t) := by
  have one := D7.Zero.one_expansion b
  have h := D7.Zero.eps_expansion b
  have f := D7.Zero.side_expansion y z a b s
  exact (((f 0).add (h.mul (f 1))).add
    (((one.add h).mul (D7.Zero.fixed_expansion b a)).mul (f 2))).mul
      (D7.Zero.side_expansion y z a b t 0)

lemma piece_known (e : StarData s t u v) : starPiece y z a eps 0 s t=starPiece y z a eps 0 u v := by
  have he (w : Trunk.Side) : sideJet y z a eps 0 w 0 =
      ((widths w).map fun p => D7.Zero.childJet y a eps p 1 0).prod := by simp [sideJet,widths]
  rw [starPiece,starPiece,D7.Zero.unmarked_side y z a e.radius e.spokes,he t,he v,e.isolates]

lemma piece_slope (h : D7.Zero.RegularShares y a) (s t : Trunk.Side) :
    (starPiece y z a 0 1 s t).fst = starWeight y a s*plain y a t ∧
    (starPiece y z a 0 1 s t).snd = starTotal y z a s t := by
  rw [starPiece,D7.Zero.off_side y z a h,D7.Zero.on_side y z a h,D7.Zero.off_side y z a h]
  simp [starTotal,starLabels,starWeight]
  ring

lemma lit_weight (t : Trunk.Side) : (sideJet y z a 0 1 t 1).fst=litWeight y a t := by
  change jetBase (sideJet y z a 0 1 t 1)=_
  rw [sideJet,map_mul,map_multiset_prod,Multiset.map_map]
  simp [jetBase_value,litWeight,widths,Multiset.map_map,D7.Zero.childJet,State.transfer,
    D7.Zero.selected]

lemma free_weight (h : D7.Zero.RegularShares y a) (s : Trunk.Side) :
    (sideJet y z a eps (D7.Zero.delta y) s 0).fst=plain y a s ∧
    (sideJet y z a eps (D7.Zero.delta y) s 2).fst=chosen y s ∧
    (sideJet y z a eps (D7.Zero.delta y) s 1).fst=litWeight y a s := by
  have eq (i : Fin 3) := D7.Zero.side_expansion y z a (D7.Zero.delta y) s i
  have lift (i : Fin 3) := (eq i).main.trans (eq i).constant
  rw [lift 0,lift 1,lift 2,D7.Zero.off_side y z a h,D7.Zero.on_side y z a h,lit_weight]
  simp

def litSurcharge (s t : Trunk.Side) :=
  (y*plain y a s + a*chosen y s)*z^leaves t*litWeight y a t -
    y*starWeight y a s*plain y a t*rootLoad y z t

def starRead (s t : Trunk.Side) :=
  y*D7.Zero.delta y * starTotal y z a s t + litSurcharge y z a s t

lemma split_star (s t : Trunk.Side) :
    starJoin y z a s t=pin y*starPiece y z a eps (D7.Zero.delta y) s t +
      eps*((pin y*sideJet y z a eps (D7.Zero.delta y) s 0+
        eps*pin y*sideJet y z a eps (D7.Zero.delta y) s 1+
        (1+eps)*pin a*sideJet y z a eps (D7.Zero.delta y) s 2)*
        pin (z^leaves t)*sideJet y z a eps (D7.Zero.delta y) t 1) := by
  simp [starJoin,State.joined,State.vertex,State.transfer,Fin.sum_univ_three,litInput,starPiece]
  ring

lemma read_sum (h : D7.Zero.RegularShares y a) (s t : Trunk.Side) :
    (increment (-rootLoad y z t)*starJoin y z a s t).snd =
      y*(starPiece y z a eps 0 s t).snd + starRead y z a s t := by
  have e := piece_expansion y z a (D7.Zero.delta y) s t
  obtain ⟨fst,snd⟩ := piece_slope y z a h s t
  simp only [split_star,DualNumber.snd_mul,TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_add,
    TrivSqZeroExt.snd_add,TrivSqZeroExt.fst_one,D7.Zero.pin_fst,D7.Zero.pin_snd,D7.Zero.increment_fst,
    D7.Zero.increment_snd,fst_eps,snd_eps,e.slope,e.main,e.constant,fst,snd,
    (free_weight y z a h s).1,(free_weight y z a h s).2.1,(free_weight y z a h t).2.2,
    starRead,litSurcharge]
  ring

theorem StarData.read (e : StarData s t u v) (hy : y≠0) (h : y+a=z*(1+a))
    (reg : D7.Zero.RegularShares y a) : starRead y z a s t=starRead y z a u v := by
  have k := congrArg TrivSqZeroExt.snd (star_join_eq y z a e.toOne hy h)
  rw [read_sum y z a reg,read_sum y z a reg,piece_known y z a e] at k
  exact add_left_cancel k

end D7.RowRec
