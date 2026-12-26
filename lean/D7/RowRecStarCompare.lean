import D7.RowRecStarBase

/-!
# A comparison regular at the terminal base point

The parameter w is the inverse of the third-state weight a. After
clearing one power of w per zero child all three products are regular
at w=0. There is no division by the star component.
-/

noncomputable section
namespace D7.RowRec
open Trunk (degree leaves widths zeroRows)
open D7.Zero (plain chosen rowWeight phi residualSum posStars)

variable {K : Type} [Field K] (y z a w : K) {s t u v : Trunk.Side}

def isoProduct (t : Trunk.Side) := ((widths t).map fun p => y+a*y^p).prod

def headEntry (t : Trunk.Side) := z^leaves t*y^(posStars t).card

def lowPlate (s : Trunk.Side) := ((widths s).map fun p => w+y^p).prod

def highPlate (s : Trunk.Side) := ((widths s).map fun p => w*y+y^p).prod

def topPlate (s : Trunk.Side) := w^((zeroRows s).card-1)*chosen y s

def summedLabels (s t : Trunk.Side) :=
  rowWeight z (phi y a) s+rowWeight z (phi y a) t

def slotValue (y P C F R : K) (m : ℕ) :=
  (y*P+C)*R-y*(P+C)*F*y^m

lemma raw_read (hy : y≠0) (s t : Trunk.Side) :
    starRead y z a s t =
    (1-y)*plain y a t*((plain y a s+a*chosen y s)*summedLabels y z a s t+
      a*chosen y s*residualSum y z a s) +
    headEntry y z t*slotValue y (plain y a s) (a*chosen y s) (plain y a t)
      (isoProduct y a t) (widths t).card := by
  have d : y*D7.Zero.delta y=1-y := by rw [D7.Zero.delta,mul_sub,mul_inv_cancel₀ hy,mul_one]
  rw [starRead,d,litSurcharge,litWeight,rootLoad,D7.Zero.active_count,pow_add]
  unfold starTotal starLabels starWeight summedLabels headEntry slotValue isoProduct
  ring

lemma raw_comparison (e : StarData s t u v) (hy : y≠0) (h : y+a=z*(1+a))
    (reg : D7.Zero.RegularShares y a) :
    (1-y)*plain y a t*((plain y a s+a*chosen y s)*
      (summedLabels y z a s t-summedLabels y z a u v)+
      a*chosen y s*(residualSum y z a s-residualSum y z a u))+
    (headEntry y z t-headEntry y z v)*slotValue y (plain y a s) (a*chosen y s)
      (plain y a t) (isoProduct y a t) (widths t).card=0 := by
  have k := e.read y z a hy h reg
  rw [raw_read _ _ _ hy,raw_read _ _ _ hy] at k
  have bt : plain y a t=plain y a v := by rw [plain,plain,e.isolates]
  have bs : plain y a s=plain y a u := by rw [plain,plain,e.spokes]
  have cs : chosen y s=chosen y u := by rw [chosen,chosen,e.radius,e.spokes]
  have it : isoProduct y a t=isoProduct y a v := by rw [isoProduct,isoProduct,e.isolates]
  rw [←bt,←bs,←cs,←it,←e.isolates] at k
  linear_combination k

lemma low_plate (ha : w*a=1) (s : Trunk.Side) :
    lowPlate y w s=w^(widths s).card*plain y a s := by
  have e (p : ℕ) : w+y^p=w*D7.Zero.offFactor y a p := by
    rw [D7.Zero.offFactor,mul_add,mul_one,←mul_assoc,ha,one_mul]
  rw [lowPlate,plain,D7.Zero.offWeight,funext e,Multiset.prod_map_mul,Multiset.map_const',
    Multiset.prod_replicate]

lemma high_plate (ha : w*a=1) (s : Trunk.Side) :
    highPlate y w s=w^(widths s).card*isoProduct y a s := by
  have e (p : ℕ) : w*y+y^p=w*(y+a*y^p) := by rw [mul_add,←mul_assoc w a,ha,one_mul]
  rw [highPlate,isoProduct,funext e,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate]

lemma top_plate (ha : w*a=1) (ne : zeroRows s≠0) :
    topPlate y w s=w^(widths s).card*(a*chosen y s) := by
  have pos := Multiset.card_pos.mpr ne
  rw [topPlate,Trunk.zero_widths]
  conv => rhs; lhs; rhs; rw [←Nat.sub_add_cancel pos]
  rw [pow_succ,mul_assoc,←mul_assoc w,ha,one_mul]

lemma star_comparison (e : StarData s t u v) (hy : y≠0) (h : y+a=z*(1+a))
    (reg : D7.Zero.RegularShares y a) (ha : w*a=1) :
    (1-y)*lowPlate y w t*((lowPlate y w s+topPlate y w s)*
      (summedLabels y z a s t-summedLabels y z a u v)+
      topPlate y w s*(residualSum y z a s-residualSum y z a u))+
    (headEntry y z t-headEntry y z v)*slotValue y (lowPlate y w s) (topPlate y w s)
      (lowPlate y w t) (highPlate y w t) (widths t).card=0 := by
  have he := raw_comparison y z a e hy h reg
  rw [low_plate y a w ha,low_plate y a w ha,top_plate y a w ha e.present,high_plate y a w ha]
  unfold slotValue at he ⊢
  linear_combination w^(widths s).card*w^(widths t).card * he

end D7.RowRec
