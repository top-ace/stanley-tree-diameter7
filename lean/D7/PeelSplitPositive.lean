import D7.PeelSplit

/-!
# Components of the induced positive forest

Singleton terminals, the stars detached by deleting a zero centre, and
the remaining centre component are recorded with multiplicity. The
product proof recovers their orders and their complete cut tables.
-/

noncomputable section
namespace D7.Zero
open D7.Cuts D7.Trunk

def singletonPart : Component := ⟨1,leaf,tree_leaf⟩
def starPart (a : Trunk.Star) : Component := ⟨starOrder a,rooted 1 a,tree_rooted_one a⟩
def rootPart (s : Trunk.Side) : Component := ⟨rootOrder s,rootTable s,tree_root s⟩
def pairPart (s t : Trunk.Side) : Component :=
  ⟨rootOrder s + rootOrder t,graft (rootTable s) (rootTable t),tree_graft (tree_root s) (tree_root t)⟩

def singletonParts (s : Trunk.Side) := Multiset.replicate (widths s).sum singletonPart

def apart (s t : Trunk.Side) : Multiset Component :=
  (posStars s).map starPart + (rootPart t ::ₘ singletonParts t)

def positiveParts (s t : Trunk.Side) : Multiset Component :=
  if leaves s = 0 then apart s t
  else if leaves t = 0 then apart t s
  else singletonParts s + singletonParts t + {pairPart s t}

lemma product_add (M N : Multiset Component) :
    componentProduct (M+N) = componentProduct M * componentProduct N := by
  simp [componentProduct]

lemma product_cons (a : Component) (M : Multiset Component) :
    componentProduct (a ::ₘ M) = componentPoly a * componentProduct M := by
  simp [componentProduct]

lemma singleton_poly : componentPoly singletonPart = x₁ := by
  simp [componentPoly,singletonPart,sum_table,leaf,close,Power.term,x₁]

lemma product_singletons (s : Trunk.Side) : componentProduct (singletonParts s) = extras s := by
  rw [componentProduct,singletonParts,Multiset.map_replicate,Multiset.prod_replicate,
    singleton_poly,extras]

lemma product_apart (s t : Trunk.Side) :
    componentProduct (apart s t) = withoutRoot s * (extras t * withRoot t) := by
  rw [apart,product_add,product_cons,product_singletons,mul_comm (componentPoly _)]
  rw [componentProduct,Multiset.map_map]
  rfl

lemma product_positive (s t : Trunk.Side) :
    componentProduct (positiveParts s t) = positiveForest s t := by
  rw [positiveParts,positiveForest]
  split_ifs
  · exact product_apart _ _
  · exact product_apart _ _
  rw [product_add,product_add,product_singletons,product_singletons]
  simp [componentProduct,componentPoly,pairPart,withPair]

theorem recover_components {s t u v : Trunk.Side} (m : Trunk.Match s t u v)
    (h : NoZeroEdge s t) (h' : NoZeroEdge u v) :
    (positiveParts s t).map componentData = (positiveParts u v).map componentData := by
  apply split_products
  rw [product_positive,product_positive,positive_recover m h h']

def partCuts (c : Component) := (c.order, data c.table)

lemma encode_part_injective :
    Function.Injective (fun z : ℕ × Graph.Data => (z.1,Power.encode (fun _ => 1) z.2)) := by
  intro a b e
  have p := congrArg Prod.fst e
  have q := congrArg Prod.snd e
  exact Prod.ext p (Power.no_loss q)

theorem recover_component_cuts {s t u v : Trunk.Side} (m : Trunk.Match s t u v)
    (h : NoZeroEdge s t) (h' : NoZeroEdge u v) :
    (positiveParts s t).map partCuts = (positiveParts u v).map partCuts := by
  apply Multiset.map_injective encode_part_injective
  rw [Multiset.map_map,Multiset.map_map]
  exact recover_components m h h'

def partDiameter (c : Component) : ℕ := (Distance.linear Distance.tally (data c.table)).natDegree

theorem recover_diameters {s t u v : Trunk.Side} (m : Trunk.Match s t u v)
    (h : NoZeroEdge s t) (h' : NoZeroEdge u v) :
    (positiveParts s t).map partDiameter = (positiveParts u v).map partDiameter := by
  have e := congrArg (Multiset.map (fun z : ℕ × Graph.Data =>
    (Distance.linear Distance.tally z.2).natDegree)) (recover_component_cuts m h h')
  rw [Multiset.map_map,Multiset.map_map] at e
  exact e

/-- For every tree realizing the component cuts this index is its
ordinary graph diameter, including the singleton case. -/
theorem part_diameter_correct {V : Type} [Fintype V] {G : SimpleGraph V}
    (hg : G.IsTree) {c : Component} (e : data c.table = Graph.invariant G) :
    partDiameter c = G.diam := by
  rw [partDiameter,e,← Distance.from_cuts hg]
  apply le_antisymm
  · by_contra! h
    have t := Distance.beyond hg h
    have ne : Distance.ordered G ≠ 0 := by
      intro hz
      have p := Distance.diameter_term hg
      rw [hz,Polynomial.coeff_zero] at p
      exact (lt_irrefl _ p).elim
    exact Polynomial.leadingCoeff_ne_zero.mpr ne t
  exact Polynomial.le_natDegree_of_ne_zero (Distance.diameter_term hg).ne'

end D7.Zero
