import D7.ZeroPathBalance

/-!
# Incidence coefficients at the four actual positions

After the common type factors are removed, the singleton, all-pair,
all-triple and full-set contributions vanish against the known
weight-class totals. The surviving polynomial is pathTerm.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {K : Type} [Field K]

def hubTerm (g x y z w : K) := g*y*(1-x)*(1+g*w-z*(1-w))

def endTerm (g x y z w : K) :=
  g*x*(1+g*w+g*z*(1-w)) - g*x*y*(1+g*w-z*(1-w))

lemma hub_entry {s t : Trunk.Side} {p q : ℕ} (y a : K) (hs : widths s = {p})
    (ht : widths t = {q}) :
    centreW y a s t = hubTerm a (y^p) (y^degree s) (y^degree t) (y^q) := by
  simp only [centreW,chosen,plain,onWeight,offWeight,hs,ht,hubTerm,onFactor,offFactor,
    Multiset.map_singleton,Multiset.prod_singleton]
  ring

lemma end_formula (g x y z w : K) (fx : 1+g*x ≠ 0) (hx : 1-x ≠ 0) :
    ((1+g*x)*(1+g*w)+g*(y*(1-x)*(1+g*w)+(1+g*x)*(z*(1-w))-y*(1-x)*(z*(1-w)))) *
      (g*x/(1+g*x)) - hubTerm g x y z w * (g*x/(1+g*x) - (-x)/(1-x)) =
    endTerm g x y z w := by
  rw [hubTerm,endTerm]
  field_simp
  ring

lemma end_entry {s t : Trunk.Side} {p q : ℕ} (y a : K) (reg : RegularShares y a)
    (hs : widths s = {p}) (ht : widths t = {q}) :
    childW y a s t p = endTerm a (y^p) (y^degree s) (y^degree t) (y^q) := by
  have hp : 0 < p := widths_positive s p (by simp [hs])
  obtain ⟨fx,hx⟩ := reg p hp
  rw [childW,hub_entry y a hs ht]
  simp only [totalW,plain,chosen,onWeight,offWeight,hs,ht,Multiset.map_singleton,
    Multiset.prod_singleton,gap,psi,phi,offFactor,onFactor]
  exact end_formula a _ _ _ _ fx hx

lemma path_reduce (g x y z w l c d r : K)
    (h0 : l+c+d+r=0) (h1 : x*l+y*c+z*d+w*r=0)
    (h2 : x^2*l+y^2*c+z^2*d+w^2*r=0) (h3 : y*z*w*l+x*z*w*c+x*y*w*d+x*y*z*r=0)
    (h : endTerm g x y z w*l + hubTerm g x y z w*c + hubTerm g w z y x*d +
      endTerm g w z y x*r = 0) :
    g*(1+g)*pathTerm x y z w l c d r = 0 := by
  simp only [endTerm,hubTerm] at h
  unfold pathTerm
  linear_combination
    (-(g^2)*(x*y*z+x*y*w+x*z*w+y*z*w) + g*(1+g)*(x*y*z+y*z*w) - g*x*y*z*w)*h0 +
    (g+g^2*(x+y+z+w))*h1 - g^2*h2 + g^2*h3 - h

lemma reduce_weights {p a b q : ℕ} (g y l c d r : K)
    (agg : ∀ f : ℕ → K, f p*l+f a*c+f b*d+f q*r=0)
    (h : endTerm g (y^p) (y^a) (y^b) (y^q)*l +
      hubTerm g (y^p) (y^a) (y^b) (y^q)*c + hubTerm g (y^q) (y^b) (y^a) (y^p)*d +
      endTerm g (y^q) (y^b) (y^a) (y^p)*r = 0) :
    g*(1+g)*pathTerm (y^p) (y^a) (y^b) (y^q) l c d r = 0 := by
  refine path_reduce _ _ _ _ _ _ _ _ _ ?_ (agg (fun i => y^i)) (agg (fun i => (y^i)^2)) ?_ h
  · simpa using agg (fun _ => 1)
  have e := agg (fun i => y^(p+a+b+q-i))
  rw [show p+a+b+q-p=a+b+q by omega,show p+a+b+q-a=p+b+q by omega,
    show p+a+b+q-b=p+a+q by omega,Nat.add_sub_cancel] at e
  simpa only [pow_add] using e

lemma polynomial_path {p a b q : ℕ} {l c d r : LabelField}
    (h : formalA*(1+formalA) * pathTerm (formalY^p) (formalY^a) (formalY^b) (formalY^q)
      (constY l) (constY c) (constY d) (constY r) = 0) :
    pathEquation p a b q l c d r = 0 := by
  have g : formalA ≠ 0 := embedY_ne (tilt_ne formalZ_ne)
  have f : 1 + formalA ≠ 0 := by
    change 1+embedY LabelField (tiltPoly formalZ) ≠ 0
    rw [←map_one (embedY LabelField),←map_add]
    apply embedY_ne
    intro k
    have e := congrArg (Polynomial.eval formalZ) k
    simp [diagonal_tilt] at e
  have hz := (mul_eq_zero.mp h).resolve_left (mul_ne_zero g f)
  apply embedY_inj LabelField
  rw [map_zero]
  simpa only [pathEquation,map_add,map_mul,map_pow,pow_add,
    pathTerm,formalY,varY,constY] using hz

end D7.Zero
