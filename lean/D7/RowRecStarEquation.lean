import D7.RowRecStarCorner

/-!
# The first variation for the single edge and one isolate

After removal of the augmented row the unknown head enters with a
single scalar multiplier. It is affine in the third-state weight.
-/

noncomputable section
namespace D7.RowRec
open Trunk (widths degree leaves zeroRows)
open D7.Zero (plain chosen phi rowWeight centreSum residualSum labelSum posStars)

variable {K : Type} [Field K] (y z a : K) {s t u v : Trunk.Side}

def tipCharge (s : Trunk.Side) := labelSum z (oneRow s)

def edgeValue (A P a : K) := 1+a*(P+A-A*P)

def edgeInfo (A P T C : K) := A*(1-P)*T+P*(1-A)*C

def headCoefficient (y a A P T k : K) :=
  edgeValue A P a*T*(y*k-1)+k*A*(1-P)*(y+a*T)

lemma tip_extract (h : (zeroRows s).card=1) (f : ℕ → K) :
    rowWeight z f s=f (spoke s)*tipCharge z s := by
  rw [rowWeight,one_row h,Multiset.map_singleton,Multiset.sum_singleton];rfl

lemma plain_spoke (h : (zeroRows s).card=1) :
    plain y a s=1+a*y^spoke s := by
  rw [plain,D7.Zero.offWeight,one_width h,Multiset.map_singleton,Multiset.prod_singleton];rfl

lemma chosen_spoke (h : (zeroRows s).card=1) :
    chosen y s=y^degree s*(1-y^spoke s) := by
  rw [chosen,D7.Zero.onWeight,one_width h,Multiset.map_singleton,Multiset.prod_singleton];rfl

lemma edge_weight (h : (zeroRows s).card=1) :
    starWeight y a s=edgeValue (y^degree s) (y^spoke s) a := by
  rw [starWeight,plain_spoke _ _ h,chosen_spoke _ h,edgeValue]
  ring

lemma edge_labels (reg : D7.Zero.RegularShares y a) (h : (zeroRows s).card=1) :
    starLabels y z a s=a*edgeInfo (y^degree s) (y^spoke s) (centreSum y z s) (tipCharge z s) := by
  obtain ⟨b,c⟩ := reg _ (spoke_positive h)
  unfold D7.Zero.offFactor at b
  unfold D7.Zero.onFactor at c
  rw [starLabels,starWeight,residualSum,tip_extract _ h,tip_extract _ h,
    plain_spoke _ _ h,chosen_spoke _ h,D7.Zero.gap,phi,D7.Zero.psi,edgeInfo]
  unfold D7.Zero.offFactor D7.Zero.onFactor
  field_simp
  ring

lemma edge_surcharge (h : (zeroRows s).card=1) (ht : (zeroRows t).card=1) :
    litSurcharge y z a s t=(1-y)*a*z^leaves t*y^(posStars t).card *
      (y*edgeValue (y^degree s) (y^spoke s) a*y^spoke t+
        y^degree s*(1-y^spoke s)*(y+a*y^spoke t)) := by
  rw [litSurcharge,rootLoad,litWeight,D7.Zero.active_count t,one_width ht,Multiset.card_singleton,
    pow_succ,Multiset.map_singleton,Multiset.prod_singleton,edge_weight _ _ h,
    plain_spoke _ _ h,chosen_spoke _ h,plain_spoke _ _ ht,edgeValue]
  ring

lemma edge_read (hy : y≠0) (reg : D7.Zero.RegularShares y a)
    (h : (zeroRows s).card=1) (ht : (zeroRows t).card=1) :
    starRead y z a s t =
      (1-y)*a*((1+a*y^spoke t)*edgeInfo (y^degree s) (y^spoke s) (centreSum y z s)
        (tipCharge z s) + edgeValue (y^degree s) (y^spoke s) a*y^spoke t*tipCharge z t +
        z^leaves t*y^(posStars t).card *
          (y*edgeValue (y^degree s) (y^spoke s) a*y^spoke t+
            y^degree s*(1-y^spoke s)*(y+a*y^spoke t))) := by
  have b : (1+a*y^spoke t)≠0 := (reg _ (spoke_positive ht)).1
  have d : y*D7.Zero.delta y=1-y := by rw [D7.Zero.delta,mul_sub,mul_inv_cancel₀ hy,mul_one]
  rw [starRead,d,starTotal,edge_surcharge _ _ _ h ht,edge_weight _ _ h,
    plain_spoke _ _ ht,edge_labels _ _ _ reg h,tip_extract _ ht,phi,D7.Zero.offFactor]
  field_simp

theorem EdgePoint.equation [Algebra ℚ K] (e : EdgePoint s t u v) (hy : y≠0)
    (hy' : y≠1) (ha : a≠0) (rule : y+a=z*(1+a)) (reg : D7.Zero.RegularShares y a) :
    (1+a*y^spoke t)*edgeInfo (y^degree s) (y^spoke s)
      (centreSum y z s-centreSum y z u) (tipCharge z s-tipCharge z u) +
    (z^leaves t-z^leaves v)*headCoefficient y a (y^degree s) (y^spoke s)
      (y^spoke t) (y^(posStars t).card)=0 := by
  have h := e.read y z a hy rule reg
  rw [edge_read _ _ _ hy reg e.edge e.single,edge_read _ _ _ hy reg e.fst e.snd,
    ←e.radius,←e.leftWidth,←e.rightWidth,←e.neighbours] at h
  have eq : tipCharge z t-tipCharge z v= -(z^leaves t-z^leaves v) := e.augmented z
  have k := mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hy'.symm) ha) h
  unfold edgeInfo at k ⊢
  unfold headCoefficient
  linear_combination k - edgeValue (y^degree s) (y^spoke s) a * y^spoke t * eq

end D7.RowRec
