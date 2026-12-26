import D7.StateCore

/-!
# Ring homomorphisms and specialization

The transfer rules commute with arbitrary ring homomorphisms. In
particular evaluation at zero can be performed after cancelling a
common original-leaf factor, even when that factor itself vanishes.
-/

noncomputable section
namespace D7.State
open D7.Edges

variable {K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (x v y z g : K)

lemma map_tip (i : Fin 3) : f (tip z i) = tip (f z) i := by
  rcases states i with rfl|rfl|rfl <;> simp [tip]

lemma map_transfer (w : Vector3 K) (i : Fin 3) :
    f (transfer x v y g w i) =
      transfer (f x) (f v) (f y) (f g) (fun j => f (w j)) i := by
  rcases states i with rfl|rfl|rfl <;> simp [transfer]

lemma map_message (n : ℕ) (b : Shape n) (i : Fin 3) :
    f (message x v y z g n b i) = message (f x) (f v) (f y) (f z) (f g) n b i := by
  induction n generalizing i with
  | zero => exact map_tip _ _ i
  | succ n ih =>
    change Multiset (Shape n) at b
    by_cases h : b.card = 0
    · simp only [message,h,ite_true,map_tip]
    simp only [message,h,ite_false,map_transfer,map_multiset_prod,Multiset.map_map,
      Function.comp_def,ih]

lemma map_side {n : ℕ} (s : Multiset (Shape n)) (i : Fin 3) :
    f (side x v y z g s i) = side (f x) (f v) (f y) (f z) (f g) s i := by
  simp only [side,map_multiset_prod,Multiset.map_map,Function.comp_def,map_message]

lemma map_vertex (i : Fin 3) : f (vertex x y g i) = vertex (f x) (f y) (f g) i := by
  rcases states i with rfl|rfl|rfl <;> rfl

theorem map_scaledCore {n : ℕ} (s t : Multiset (Shape n)) :
    f (scaledCore x v y z g s t) = scaledCore (f x) (f v) (f y) (f z) (f g) s t := by
  simp only [scaledCore,joined,map_sum,map_mul,map_vertex,map_transfer,map_side]

end D7.State

