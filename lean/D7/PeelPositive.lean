import D7.PeelFactor

/-!
# Positive components in the original cut-table variables

The half tree left after deleting zero children has one leaf for each
terminal of a positive child. The forest after deleting its centre is
the product of these child stars. Both are encoded from actual cut
tables; the signed moment probes separate their polynomials.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Cuts D7.Trunk D7.Palette

abbrev PolyU := Power.Ring

def U (u : Table) : PolyU := Power.encode (fun _ => 1) (data u)
def x₁ : PolyU := MvPolynomial.X 1

def childStar (p : ℕ) : Table := centre (n:=0) (Trunk.star p)
def posStars (s : Trunk.Side) : Limb :=
  (s.filter fun b => label b ≠ 0).map fun b => Trunk.star (row b).card

def rootTable (s : Trunk.Side) : Table := centre (n:=1) (posStars s)
def withRoot (s : Trunk.Side) : PolyU := U (rootTable s)
def withoutRoot (s : Trunk.Side) : PolyU :=
  ((posStars s).map fun z : Trunk.Star => U (rooted 1 z)).prod

def withPair (s t : Trunk.Side) : PolyU := U (graft (rootTable s) (rootTable t))

def extras (s : Trunk.Side) : PolyU := x₁^(widths s).sum

def correction (p : ℕ) : PolyU := U (childStar p) - x₁ * x₁^p

def zeroProduct (s : Trunk.Side) : PolyU := ((widths s).map correction).prod

variable {ι : Type} [Fintype ι] (w : ι → ℚ)

def openAgree (u : Table) :=
  ∀ i, Colours.coloured w i u = w i * State.entry w (-w) u i

lemma close_probe {u : Table} (hu : openAgree w u) :
    probe w (U u) = ∑ i, w i * State.entry w (-w) u i := by
  rw [U, Colours.probe_table, Colours.view_eq]
  exact Finset.sum_congr rfl (fun i _ => hu i)

lemma agree_graft {u v : Table} (hu : openAgree w u) (hv : openAgree w v) :
    openAgree w (graft u v) := by
  intro i
  have e : Colours.view w v = ∑ j, w j * State.entry w (-w) v j := by
    rw [← close_probe w hv, U, Colours.probe_table]
  rw [Colours.coloured_graft, State.entry_graft, hu, hv, e, State.push, Pi.neg_apply]
  ring

lemma open_leaf : openAgree w leaf := by
  intro i
  rw [State.entry_leaf]
  simp [Colours.coloured, leaf, Colours.marked, Power.term]

lemma open_sprout {α : Type} (f : α → Table) (hf : ∀ x, openAgree w (f x)) (l : List α) :
    openAgree w (sprout f l) := by
  induction l with
  | nil => exact open_leaf w
  | cons x l ih => exact agree_graft w ih (hf x)

lemma open_rooted (n : ℕ) (z : Edges.Shape n) : openAgree w (rooted n z) := by
  induction n with
  | zero => exact open_leaf w
  | succ n ih => exact open_sprout w (rooted n) ih (Multiset.toList z)

lemma open_root (s : Trunk.Side) : openAgree w (rootTable s) :=
  open_sprout w (rooted 1) (open_rooted w 1) (posStars s).toList

lemma open_child (p : ℕ) : openAgree w (childStar p) :=
  open_sprout w (rooted 0) (open_rooted w 0) (Trunk.star p).toList

lemma probe_one : probe w x₁ = ∑ i, w i := by
  rw [x₁, probe_x]
  simp [sign, moment]

lemma open_child_entry (p : ℕ) (i : ι) :
    State.entry w (-w) (childStar p) i = ((∑ j, w j) - w i)^p := by
  rw [childStar, State.entry_centre (n:=0) w (-w) (Trunk.star p)]
  change ((Trunk.star p).map fun _ : Unit => State.push w (-w) (State.entry w (-w) leaf) i).prod = _
  simp [Trunk.star, State.push, State.entry_leaf, sub_eq_add_neg]

lemma open_child_probe (p : ℕ) :
    probe w (U (childStar p)) = ∑ i, w i * ((∑ j, w j) - w i)^p := by
  rw [close_probe w (open_child w p)]
  simp only [open_child_entry]

lemma entry_step (b : Limb) (s : Trunk.Side) (i : ι) :
    State.entry w (-w) (rootTable (b ::ₘ s)) i =
      (if label b = 0 then 1 else State.push w (-w) (State.entry w (-w)
        (childStar (row b).card)) i) * State.entry w (-w) (rootTable s) i := by
  have e (t : Trunk.Side) : State.entry w (-w) (rootTable t) i =
      ((posStars t).map fun z : Trunk.Star => State.push w (-w) (State.entry w (-w)
        (rooted 1 z)) i).prod := State.entry_centre (n:=1) w (-w) (posStars t) i
  rw [e,e]
  by_cases h : label b = 0
  · simp [posStars,h]
  rw [ite_eq_right h]
  have k : posStars (b ::ₘ s) = Trunk.star (row b).card ::ₘ posStars s := by
    simp [posStars,h]
  rw [k,Multiset.map_cons,Multiset.prod_cons]
  rfl

lemma deleted_step (b : Limb) (s : Trunk.Side) :
    withoutRoot (b ::ₘ s) =
      (if label b = 0 then 1 else U (childStar (row b).card)) * withoutRoot s := by
  by_cases h : label b = 0
  · simp [posStars,h,withoutRoot]
  have k : posStars (b ::ₘ s) = Trunk.star (row b).card ::ₘ posStars s := by
    simp [posStars,h]
  rw [ite_eq_right h,withoutRoot, k,Multiset.map_cons,Multiset.prod_cons]
  rfl

end D7.Zero
