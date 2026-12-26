import D7.AllCuts

/-!
# Three statistics of a random cut

X marks a retained edge and 1-X a deleted edge. A record contributes
its mass, its open component size, and the sum of squared component
sizes. All contributions are polynomials with rational coefficients.
-/

noncomputable section
open scoped Classical
open SimpleGraph Polynomial
namespace D7.Distance
open Graph Geometry Cuts

abbrev Poly := ℚ[X]

def readWeight : Edges.P →+* Poly := (compRingHom (1-X)).comp (evalRingHom 0)

lemma kept : readWeight q = X := by
  change (eval 0 q).comp (1-X) = X
  rw [q,y',eval_sub,eval_one,eval_C,Edges.y,sub_comp,one_comp,X_comp]
  ring

lemma dropped : readWeight y' = 1-X := by
  change (eval 0 y').comp (1-X) = _
  rw [y',eval_C,Edges.y,X_comp]

def beta (r : Record) := readWeight (weight r)
def openSize (r : Record) : Poly := ↑r.extra+1
def squares (p : Part) : Poly := (p.map (fun k : ℕ => (k : Poly)^2)).sum
def rootMark (r : Record) := beta r * openSize r
def pairMark (r : Record) := beta r * squares (close r)

lemma squares_close (r : Record) : squares (close r) = openSize r^2 + squares r.closed := by
  simp [squares,close,openSize]

lemma squares_add (p s : Part) : squares (p+s) = squares p + squares s := by
  simp [squares]

lemma join_beta (r s : Record) : beta (join r s) = X * beta r * beta s := by
  simp only [beta,weight_join,map_mul,kept]

lemma drop_beta (r s : Record) : beta (dropEdge r s) = (1-X) * beta r * beta s := by
  simp only [beta,weight_drop,map_mul,dropped]

lemma mass_sum (r s : Record) :
    beta (join r s) + beta (dropEdge r s) = beta r * beta s := by
  rw [join_beta,drop_beta]
  ring

lemma root_sum (r s : Record) :
    rootMark (join r s)+rootMark (dropEdge r s) =
      rootMark r * beta s + X * beta r * rootMark s := by
  have e : openSize (join r s) = openSize r + openSize s := by
    simp only [openSize,join,Nat.cast_add,Nat.cast_one]
    ring
  rw [rootMark,rootMark,join_beta,drop_beta,e,
    show openSize (dropEdge r s)=openSize r from rfl,rootMark,rootMark]
  ring

lemma pair_sum (r s : Record) :
    pairMark (join r s) + pairMark (dropEdge r s) =
      pairMark r * beta s + beta r * pairMark s + 2*X * rootMark r * rootMark s := by
  simp only [pairMark,rootMark,join_beta,drop_beta]
  simp only [squares_close,openSize,join,dropEdge,
    squares_add,Nat.cast_add,Nat.cast_one]
  ring

def tally (p : Part) : Poly :=
  readWeight (keepMass p * y'^(p.card-1)) * squares p

lemma from_unmarked (r : Record) : pairMark r = tally (close r) := by
  simp only [pairMark,beta,tally,weight,close,keepMass,Multiset.map_cons,
    Multiset.prod_cons,Multiset.card_cons,Nat.add_sub_cancel]

def linear (f : Part → Poly) : Data →+ Poly where
  toFun s := (s.map f).sum
  map_zero' := by simp
  map_add' := by intros; simp

variable {A B : Type} [Fintype A] [Fintype B] {G : SimpleGraph A} {H : SimpleGraph B}

theorem pair_read (G : SimpleGraph A) (a : A) :
    response G a pairMark = linear tally (invariant G) := by
  rw [invariant,map_sum,response]
  apply Fintype.sum_congr
  intro S
  rw [from_unmarked,close_record]
  change _ = (({profile S.val} : Data).map tally).sum
  simp

lemma relabel (f : Record → Poly) (e : G ≃g H) (a : A) :
    response G a f = response H (e a) f := by
  unfold response
  apply Fintype.sum_equiv (spanIso e)
  intro i
  exact congrArg f (record_iso (restricted e i) a)

end D7.Distance
