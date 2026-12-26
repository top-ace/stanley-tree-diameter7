import D7.SingleLinked

/-! # The linear part and the diagonal terms of the second coefficient -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero

variable {K : Type} [Field K] (y z r : K)

def sumData (L : Multiset Entry) (b f g : Kind → K) :=
  ((L.map Prod.fst).map b).sum +
  ((incidences L).map fun p => f p.1*response (z^p.2)+g p.1*(response (z^p.2))^2).sum

lemma sum_formula (L : Multiset Entry) (b f g : Kind → K) :
    sumData z L b f g =
    (L.map fun p => b p.1+f p.1*tipShares z p.2+g p.1*tipSquare z p.2).sum := by
  induction L using Multiset.induction_on with
  | empty => simp [sumData,incidences]
  | cons p L ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,←ih]
    simp only [sumData,incidences,Multiset.cons_bind,Multiset.map_cons,
      Multiset.sum_cons,Multiset.map_add,Multiset.sum_add,Multiset.map_map,Function.comp_def,
      Multiset.sum_map_add,Multiset.sum_map_mul_left,tipSquare,tipShares]
    ring

def linearTotal (L : Multiset Entry) :=
  sumData z L (fun k => -r*typeShare y z k) (fun k => -y+typeShare y z k*(y-z)) (fun _ => 0)

def diagonal (L : Multiset Entry) :=
  sumData z L (fun k => (variance (typeShare y z k)-typeShare y z k)*r^2)
    (fun k => -2*r*variance (typeShare y z k)*(y-z))
    (fun k => -(y^2)+typeShare y z k*(y^2-z^2))

def squares (L : Multiset Entry) :=
  (L.map fun p => variance (typeShare y z p.1)*(tipShares z p.2)^2).sum

lemma linear_formula (L : Multiset Entry) :
    (L.map (firstAt y z r)).sum=linearTotal y z r L := by
  rw [linearTotal,sum_formula]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro p _
  rw [firstAt]
  ring

lemma second_formula (L : Multiset Entry) :
    (L.map (secondAt y z r)).sum=diagonal y z r L+(y-z)^2*squares y z L := by
  rw [diagonal,sum_formula,squares,←Multiset.sum_map_mul_left,←Multiset.sum_map_add]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro p _
  rw [secondAt]
  ring

lemma product_formula (L : Multiset Entry) :
    (L.map (massAt y z)).prod=edgeMass y z (L.map Prod.fst)*
      startMass z ((incidences L).map Prod.snd) := by
  induction L using Multiset.induction_on with
  | empty => simp [edgeMass,startMass,incidences]
  | cons p L ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih]
    simp only [massAt,incidences,Multiset.cons_bind,Multiset.map_cons,Multiset.map_map,
      Function.comp_def,Multiset.map_add,Multiset.prod_add,Multiset.prod_cons,edgeMass,startMass]
    ring

variable {s t u v : Trunk.Side} {j : Tag}

lemma Linked.product_eq (e : Linked s t u v j) :
    ((network s t).map (massAt y z)).prod=((network u v).map (massAt y z)).prod := by
  rw [product_formula,product_formula,e.kinds,e.incidence]

lemma Linked.first_eq (e : Linked s t u v j) :
    linearTotal y z r (network s t)=linearTotal y z r (network u v) := by
  rw [linearTotal,linearTotal,sumData,sumData,e.kinds,e.incidence]

lemma Linked.diagonal_eq (e : Linked s t u v j) :
    diagonal y z r (network s t)=diagonal y z r (network u v) := by
  rw [diagonal,diagonal,sumData,sumData,e.kinds,e.incidence]

end D7.Single
